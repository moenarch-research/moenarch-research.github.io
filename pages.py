"""Builds the web pages of the moenarch-research libraries.

    python pages.py library DIR OUT [--commit SHA]   the pages of one library
    python pages.py hub OUT                          the start page of the organisation

A library page is made from files that the library has anyway: `<Lib>Test/Tour.lean` (the text and
the examples, compiled by `lake test`), `README.md`, `lakefile.toml` and the sources themselves.
"""

import argparse
import html
import json
import re
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

from markdown_it import MarkdownIt
from pygments.lexers import get_lexer_by_name
from pygments.token import Token

HERE = Path(__file__).parent
ORG = "moenarch-research"
MODIFIERS = r"(?:(?:private|protected|public|noncomputable|nonrec|partial|unsafe|local|scoped)\s+)*"
KINDS = r"theorem|lemma|def|abbrev|structure|class inductive|class|inductive|instance|opaque"
DECL = re.compile(rf"^(?:@\[[^\]]*\]\s*)*({MODIFIERS})({KINDS})\b\s*([^\s:({{\[⦃]*)")
FOLD = 5  # proofs with more lines than this are folded


def esc(text):
    return html.escape(text, quote=True)


def slug(text):
    return re.sub(r"[^\w]+", "-", re.sub(r"<[^>]+>|`", "", text).lower()).strip("-")


# ---------------------------------------------------------------- reading Lean sources


def split_statement(code):
    """Split a command into its statement and its proof or value: the first `:=`, `where` or
    line that starts with `|` outside brackets."""
    depth, i, n = 0, 0, len(code)
    while i < n:
        if code.startswith("/-", i):
            i = code.find("-/", i) + 2
            continue
        if code.startswith("--", i):
            i = code.find("\n", i) if "\n" in code[i:] else n
            continue
        c = code[i]
        if c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth -= 1
        elif depth == 0:
            if code.startswith(":=", i) or re.match(r"\n\s*\| ", code[i:]):
                return code[:i].rstrip(), code[i:].strip("\n")
            if re.match(r"\swhere\b", code[i:]):
                return code[:i].rstrip(), code[i:].strip("\n")
        i += 1
    return code.rstrip(), ""


def blocks(source):
    """The top-level pieces of a Lean file as (kind, text, line): `prose` for `/-! … -/`,
    `doc` for `/-- … -/`, `comment` for other comments, `code` for commands."""
    lines, out, i = source.split("\n"), [], 0
    while i < len(lines):
        line = lines[i]
        if not line.strip():
            i += 1
            continue
        start = i
        if line.startswith("/-"):
            while "-/" not in lines[i]:
                i += 1
            i += 1
            text = "\n".join(lines[start:i]).strip()
            kind = {"/-!": "prose", "/--": "doc"}.get(text[:3], "comment")
            body = text[3 if kind != "comment" else 2 : text.rindex("-/")].strip()
            out.append((kind, body, start + 1))
            continue
        # A command goes on over indented lines, over blank lines before indented ones, and over
        # lines that finish what `… in`, an attribute or a closing word begins.
        i += 1
        while i < len(lines):
            nxt = lines[i]
            if not nxt.strip():
                j = i
                while j < len(lines) and not lines[j].strip():
                    j += 1
                if j < len(lines) and lines[j][0] in " \t" :
                    i = j
                    continue
                break
            glued = re.search(r"\bin$", lines[i - 1]) or re.match(r"@\[[^\]]*\]$", lines[i - 1])
            if nxt[0] in " \t" or glued or re.match(r"(termination_by|decreasing_by|deriving|\|)", nxt):
                if nxt.startswith("/--"):
                    while "-/" not in lines[i]:
                        i += 1
                i += 1
                continue
            break
        out.append(("code", "\n".join(lines[start:i]).rstrip(), start + 1))
    return out


def declarations(path, lib):
    """The public named declarations of a source file and its module doc."""
    scopes, doc, found, moduledoc, headings = [], None, [], "", []
    for kind, text, line in blocks(path.read_text()):
        if kind == "prose":
            if not moduledoc and not found:
                moduledoc = text
            else:
                found.append({"heading": text})
            doc = None
            continue
        if kind == "doc":
            doc = text
            continue
        if kind == "comment":
            continue
        # Several one-line commands may follow one another without a blank line.
        first = text.split("\n")[0]
        if m := re.match(r"(?:@\[expose\]\s*)?(?:public\s+)?(?:noncomputable\s+)?(namespace|section|end|mutual)\b\s*(\S*)", first):
            word, name = m.groups()
            if word == "end":
                if scopes:
                    scopes.pop()
            else:
                scopes.append(name if word == "namespace" else "")
            doc = None
            continue
        body = re.sub(r"^(?:(?:open|variable|set_option)\b[^\n]*\bin\n)+", "", text)
        inner = re.sub(r"^/--.*?-/\n", "", body, flags=re.S)
        flat = re.sub(r"^((?:@\[[^\]]*\]\s*)+)", lambda k: k[1].replace("\n", " "), inner)
        if m := DECL.match(flat):
            mods, what, name = m.groups()
            if "private" not in mods and name:
                full = name.removeprefix("_root_.") if name.startswith("_root_.") else ".".join([s for s in scopes if s] + [name])
                statement, value = split_statement(flat)
                if what in ("structure", "class", "inductive", "class inductive"):
                    shown = flat
                elif what in ("def", "abbrev", "instance", "opaque") and flat.count("\n") < 14:
                    shown = flat
                else:
                    shown = statement
                found.append({"name": full, "kind": what, "doc": doc or "", "code": shown,
                              "line": line, "module": path_module(path, lib)})
        doc = None
    return moduledoc, found


def path_module(path, lib):
    parts = path.with_suffix("").parts
    return ".".join(parts[parts.index(lib) if lib in parts else -1 :])


# ---------------------------------------------------------------- Lean code as HTML


class Code:
    """Highlights Lean code and links names to the reference page."""

    def __init__(self, names=None, base=""):
        self.lexer = get_lexer_by_name("lean4")
        self.lexer.stripnl = self.lexer.ensurenl = False
        self.base = base
        self.full = set(names or ())
        self.suffix = {}
        self.own = set()
        for name in self.full:
            parts = name.split(".")
            for i in range(len(parts)):
                self.suffix.setdefault(".".join(parts[i:]), set()).add(name)

    def target(self, word):
        if word.startswith("."):  # `.box` may be a constructor of any type
            return None
        parts = word.strip(".").split(".")
        if parts[0] in self.own:
            parts = parts[1:]
        for i in range(len(parts)):
            key = ".".join(parts[i:])
            if key in self.full:
                return key
            hits = self.suffix.get(key, ())
            if len(hits) == 1 and len(key) > 2:
                return next(iter(hits))
        return None

    def html(self, code, here=None):
        out = []
        tokens = [(t, v) for _, t, v in self.lexer.get_tokens_unprocessed(code)]
        merged = []
        for t, v in tokens:  # glue `a`, `.`, `b` into one name
            if merged and merged[-1][0] == "name" and (t in Token.Name or v == ".") and re.match(r"[\w.«»'₀-₉!?]", v):
                merged[-1] = ("name", merged[-1][1] + v)
            elif t in Token.Name and re.match(r"[\w«]", v):
                merged.append(("name", v))
            else:
                merged.append((t, v))
        for i, (t, v) in enumerate(merged):
            text = esc(v)
            if t == "name":
                goal = self.target("." * (i > 0 and merged[i - 1][1].endswith(".")) + v)
                command = i > 0 and merged[i - 1][1].endswith("#")  # `#eval` is not a name
                if goal and goal != here and not command:
                    text = f'<a href="{self.base}#{esc(goal)}">{text}</a>'
                out.append(text)
                continue
            css = ("k" if t in Token.Keyword else "c" if t in Token.Comment else
                   "s" if t in Token.Literal.String else "n" if t in Token.Literal.Number else "")
            out.append(f'<span class="{css}">{text}</span>' if css else text)
        return "".join(out)


# ---------------------------------------------------------------- figures


def figure(text):
    """A graph drawing. Lines:

        w0 (0,0) "w₀" "p, q" .accent      a node: place on a grid, label, note below, class
        w0 -> w1 "R" .dashed              an arrow; `--` a line, `<->` both ways; `.curve` bends it
        caption: …                        the text below, Markdown
    """
    nodes, edges, caption, bad = {}, [], "", []
    for raw in text.strip().split("\n"):
        line = raw.strip()
        if not line:
            continue
        if line.startswith("caption:"):
            caption = line[8:].strip()
        elif caption and not re.match(r"\S+\s+(\(|->|--|<->)", line):
            caption += " " + line
        elif m := re.match(r'(\S+)\s+\(\s*(-?[\d.]+)\s*,\s*(-?[\d.]+)\s*\)\s*((?:"[^"]*"\s*)*)((?:\.[\w-]+\s*)*)$', line):
            texts = re.findall(r'"([^"]*)"', m[4])
            nodes[m[1]] = {"x": float(m[2]) * 150, "y": float(m[3]) * 100, "label": texts[0] if texts else m[1],
                           "note": texts[1] if len(texts) > 1 else "", "css": m[5].replace(".", " ").strip()}
        elif m := re.match(r'(\S+)\s+(->|--|<->)\s+(\S+)\s*(?:"([^"]*)")?\s*((?:\.[\w-]+\s*)*)$', line):
            edges.append((m[1], m[2], m[3], m[4] or "", m[5].replace(".", " ").split()))
        else:
            bad.append(raw)
    unknown = [e for e in edges if e[0] not in nodes or e[2] not in nodes]
    if bad or unknown or not nodes:
        raise SystemExit(f"figure: cannot read {bad or unknown or 'an empty figure'}")
    for node in nodes.values():
        node["w"] = max(22, 5 + 4.6 * len(node["label"]))
    ys = [n["y"] for n in nodes.values()]
    reach = {k: max(n["w"], 3.7 * len(n["note"])) + 12 for k, n in nodes.items()}
    left, top = min(n["x"] - reach[k] for k, n in nodes.items()), min(ys) - 62
    width, height = max(n["x"] + reach[k] for k, n in nodes.items()) - left, max(ys) + 58 - top
    svg = []
    for a, how, b, label, css in edges:
        p, q = nodes[a], nodes[b]
        classes = " ".join(["edge", *[c for c in css if c != "curve"]])
        ends = ("" if how == "--" else ' marker-end="url(#arrow)"') + (' marker-start="url(#arrow)"' if how == "<->" else "")
        if a == b:
            x, y, w = p["x"], p["y"], p["w"]
            path, lx, ly = f"M{x - 9:.1f} {y - 21:.1f}C{x - 26:.1f} {y - 56:.1f} {x + 26:.1f} {y - 56:.1f} {x + 9:.1f} {y - 21:.1f}", x, y - 52
        else:
            dx, dy = q["x"] - p["x"], q["y"] - p["y"]
            length = (dx * dx + dy * dy) ** 0.5
            ux, uy = dx / length, dy / length
            bend = 34 if "curve" in css or (how == "->" and any(e[0] == b and e[2] == a and e[1] == "->" for e in edges)) else 0
            cx, cy = (p["x"] + q["x"]) / 2 + uy * bend * 1.4, (p["y"] + q["y"]) / 2 - ux * bend * 1.4

            def rim(node, tx, ty):
                vx, vy = tx - node["x"], ty - node["y"]
                scale = 1 / (((vx / (node["w"] + 5)) ** 2 + (vy / 26) ** 2) ** 0.5)
                return node["x"] + vx * scale, node["y"] + vy * scale

            (x1, y1), (x2, y2) = rim(p, cx, cy), rim(q, cx, cy)
            path = f"M{x1:.1f} {y1:.1f}" + (f"Q{cx:.1f} {cy:.1f} {x2:.1f} {y2:.1f}" if bend else f"L{x2:.1f} {y2:.1f}")
            mx, my = (x1 + 2 * cx + x2) / 4, (y1 + 2 * cy + y2) / 4
            lx, ly = mx + uy * 13, my - ux * 13 + 4
        svg.append(f'<path class="{esc(classes)}" d="{path}"{ends}/>')
        if label:
            svg.append(f'<text class="edge-label" x="{lx:.1f}" y="{ly:.1f}">{esc(label)}</text>')
    for node in nodes.values():
        svg.append(f'<g class="node {esc(node["css"])}"><ellipse cx="{node["x"]}" cy="{node["y"]}" rx="{node["w"]:.1f}" ry="22"/>'
                   f'<text x="{node["x"]}" y="{node["y"] + 5}">{esc(node["label"])}</text>'
                   + (f'<text class="note" x="{node["x"]}" y="{node["y"] + 40}">{esc(node["note"])}</text>' if node["note"] else "") + "</g>")
    words = re.sub(r"[`*]", "", caption) or "Diagram"
    return (f'<figure><div class="scroll"><svg viewBox="{left:.0f} {top:.0f} {width:.0f} {height:.0f}" width="{width:.0f}" height="{height:.0f}" role="img" aria-label="{esc(words)}">'
            '<defs><marker id="arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="8" markerHeight="8" orient="auto-start-reverse"><path d="M0 1 10 5 0 9z"/></marker></defs>'
            + "".join(svg) + "</svg></div>" + (f"<figcaption>{MarkdownIt("commonmark", {"typographer": True}).enable("smartquotes").renderInline(caption)}</figcaption>" if caption else "") + "</figure>")


# ---------------------------------------------------------------- Markdown


class Text:
    def __init__(self, code, root=None, blob=""):
        self.code, self.root, self.blob = code, root, blob
        self.md = MarkdownIt("commonmark", {"typographer": True}).enable(["table", "smartquotes"])
        self.headings = []

    def html(self, text, shift=0, collect=False, prefix=""):
        env, tokens = {}, self.md.parse(text)
        out = []
        for i, token in enumerate(tokens):
            if token.type == "heading_open":
                level = min(6, int(token.tag[1]) + shift)
                close = next(t for t in tokens[i:] if t.type == "heading_close")
                token.tag = close.tag = f"h{level}"
                title = tokens[i + 1].content
                anchor = prefix + slug(title)
                token.attrSet("id", anchor)
                if collect:
                    self.headings.append((level, title, anchor))
            elif token.type == "table_open":
                token.type, token.tag = "html_block", ""
                token.content = '<div class="scroll"><table>'
            elif token.type == "table_close":
                token.type, token.tag = "html_block", ""
                token.content = "</table></div>\n"
            elif token.type == "fence" and token.info.strip() == "figure":
                token.type, token.content = "html_block", figure(token.content)
            elif token.type == "fence":
                lean = token.info.strip() == "lean"
                body = self.code.html(token.content.rstrip()) if lean else esc(token.content.rstrip())
                token.type, token.content = "html_block", f"<pre><code>{body}</code></pre>\n"
            elif token.type == "inline":
                self.inline(token)
            out.append(token)
        return self.md.renderer.render(out, self.md.options, env)

    def inline(self, token):
        kids = token.children or []
        if len(kids) == 1 and kids[0].type == "image" and kids[0].attrs["src"].endswith(".svg") and self.root:
            path = self.root / kids[0].attrs["src"]
            kids[0].type = "html_inline"
            kids[0].content = f'<span class="drawing" role="img" aria-label="{esc(kids[0].content)}">{path.read_text()}</span>'
        for kid in kids:
            if kid.type == "link_open":
                href = kid.attrs["href"]
                if not re.match(r"[a-z]+:|#|/", href):
                    kid.attrSet("href", self.blob + href)
            elif kid.type == "code_inline" and self.code:
                goal = self.code.target(kid.content) if re.fullmatch(r"[\w.']+", kid.content) else None
                if goal:
                    kid.type = "html_inline"
                    kid.content = f'<a class="name" href="{self.code.base}#{esc(goal)}"><code>{esc(kid.content)}</code></a>'
        # No link inside a link.
        depth = 0
        for kid in kids:
            depth += {"link_open": 1, "link_close": -1}.get(kid.type, 0)
            if depth and kid.type == "html_inline" and kid.content.startswith('<a class="name"'):
                kid.content = re.sub(r"^<a[^>]*>|</a>$", "", kid.content)


def page(title, description, body, css="/style.css", active=""):
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(title)}</title>
<meta name="description" content="{esc(description)}">
<meta property="og:title" content="{esc(title)}">
<meta property="og:description" content="{esc(description)}">
<meta name="color-scheme" content="light dark">
<link rel="icon" href="/icon.svg" type="image/svg+xml">
<link rel="stylesheet" href="{css}">
</head>
<body>
<a class="skip" href="#main">Skip to the text</a>
{body}
</body>
</html>
"""


# ---------------------------------------------------------------- a library


def tour(text, md, code):
    """The tour file as HTML: prose blocks as Markdown, commands as code with long proofs folded."""
    out, run, doc = [], [], None
    pieces = blocks(text)
    names = {m[3] for kind, t, _ in pieces if kind == "code" for line in t.split("\n") if (m := DECL.match(line)) and m[3]}
    code.own = names
    started = False

    def flush():
        if run:
            out.append('<div class="lean">' + "".join(run) + "</div>")
            run.clear()

    for kind, body, _ in pieces:
        if kind == "prose":
            started = True
            flush()
            out.append(md.html(body, shift=1, collect=True))
        elif not started or kind == "comment":
            continue
        elif kind == "doc":
            doc = body
        else:
            lines = [x for x in body.split("\n") if not re.match(r"(namespace|end)\b", x)]
            body = "\n".join(lines).strip("\n")
            if not body:
                continue
            if m := re.match(r"#guard_msgs\b[^\n]*in\n(#\w+.*)$", body, re.S):
                answer = re.sub(r"^(info|error|warning):\s*", "", doc or "")
                run.append(f'<pre><code>{code.html(m[1])}</code></pre><pre class="output"><code>{esc(answer)}</code></pre>')
                doc = None
                continue
            if doc:
                run.append(f'<div class="says">{md.html(doc)}</div>')
                doc = None
            statement, proof = split_statement(body)
            if DECL.match(re.sub(r"^(open|variable)[^\n]*in\n", "", body)) is None and not re.match(r"(open[^\n]*in\n)?example\b", body):
                statement, proof = body, ""
            if proof.count("\n") >= FOLD and "where" not in proof[:7] and not re.match(r"\s*\|", proof) and not re.search(r"^(noncomputable )?(def|abbrev|instance)\b", body, re.M):
                run.append(f'<pre><code>{code.html(statement)}</code></pre><details><summary>Proof, {proof.count(chr(10)) + 1} lines</summary><pre><code>{code.html(proof)}</code></pre></details>')
            else:
                run.append(f"<pre><code>{code.html(body)}</code></pre>")
    flush()
    code.own = set()
    return "\n".join(out)


def sections(readme):
    """The README as {heading: text}, split at second-level headings."""
    parts = re.split(r"^## (.+)$", readme, flags=re.M)
    return dict(zip(parts[1::2], (p.strip() for p in parts[2::2])))


def library(root, out, commit):
    root, out = Path(root), Path(out)
    lake = tomllib.loads((root / "lakefile.toml").read_text())
    lib, repo = lake["name"], lake["homepage"].rstrip("/").split("/")[-1]
    data = json.loads((HERE / "libraries.json").read_text())
    entry = next((x for g in data["groups"] for x in g["libraries"] if x["repo"] == repo), None)
    description = lake["description"].rstrip(".") + "."
    source = f"https://github.com/{ORG}/{repo}"
    blob = f"{source}/blob/{commit}/"

    files = sorted((root / lib).rglob("*.lean"))
    readme = sections((root / "README.md").read_text())
    order = re.findall(r"\]\(([\w/]+\.lean)\)", readme.get("Contents", ""))  # the order of the README table
    files.sort(key=lambda p: order.index(str(p.relative_to(root))) if str(p.relative_to(root)) in order else 999)
    modules = [(f.relative_to(root), *declarations_of(f, root, lib)) for f in files]
    names = [d["name"] for _, _, found in modules for d in found if "name" in d]
    reference_base = f"/{repo}/reference/"

    code = Code(names, reference_base)
    text = Text(code, root, blob)
    tour_file = root / f"{lib}Test" / "Tour.lean"
    if not tour_file.exists():
        raise SystemExit(f"{tour_file} is missing")
    body = tour(tour_file.read_text(), text, code)

    more = []
    for title in ("Use", "Scope", "Related work", "References", "Checks"):
        if title in readme:
            part = readme[title]
            text.headings.append((2, {"Scope": "What is not covered"}.get(title, title), slug(title)))
            more.append(f'<section><h2 id="{slug(title)}">{text.headings[-1][1]}</h2>{text.html(part, shift=1)}</section>')

    toc = "".join(f'<li><a href="#{a}">{MarkdownIt().renderInline(t)}</a></li>' for level, t, a in text.headings if level == 2)
    nav = f'<nav class="side" aria-label="Contents"><a class="home" href="/">moenarch-research</a><ol>{toc}</ol></nav>'
    lean = (root / "lean-toolchain").read_text().split(":")[-1].strip().removeprefix("v")
    head = (f'<header><h1>{esc(repo)}</h1><p class="lead">{esc(description)}</p>'
            f'<p class="facts">Version {esc(lake["version"])} · Lean {esc(lean)} with Mathlib · Apache 2.0</p>'
            f'<p class="facts"><a href="{reference_base}">Definitions and theorems</a> · <a href="{source}">Source on GitHub</a></p></header>')
    near = ""
    if entry and entry.get("see"):
        every = {x["repo"]: x for g in data["groups"] for x in g["libraries"]}
        links = ", ".join(f'<a href="{home(every[r])}">{r}</a>' for r in entry["see"])
        near = f'<p>Neighbouring libraries: {links}.</p>'
    foot = (f'<footer>{near}<p>The Lean code in the tour is part of the library’s tests and is compiled in CI. '
            f'This page was built from <a href="{source}/commit/{commit}">{esc(commit[:7])}</a>.</p></footer>')
    out.mkdir(parents=True, exist_ok=True)
    (out / "index.html").write_text(page(f"{repo}: {description.rstrip('.')}", description,
        f'<div class="layout">{nav}<main id="main">{head}{body}{"".join(more)}{foot}</main></div>'))
    reference(out, repo, lib, modules, code, blob, source, commit)
    print(f"{repo}: {len(names)} declarations, {len(text.headings)} sections")


def declarations_of(path, root, lib):
    doc, found = declarations(path, lib)
    for d in found:
        if "name" in d:
            d["path"] = path.relative_to(root)
    return doc, found


def reference(out, repo, lib, modules, code, blob, source, commit):
    code = Code([d["name"] for _, _, found in modules for d in found if "name" in d], "")
    text = Text(code, None, blob)
    toc, body = [], []
    for path, doc, found in modules:
        module = ".".join(path.with_suffix("").parts)
        toc.append(f'<li><a href="#{module}">{esc(module.removeprefix(lib + "."))}</a></li>')
        doc = re.sub(r"\A# .+\n?", "", doc)
        title = re.match(r"\A# (.+)", next((d for p, d, _ in modules if p == path), ""))
        body.append(f'<section class="module"><h2 id="{module}">{esc(module)}</h2>'
                    + (f'<p class="lead">{MarkdownIt().renderInline(title[1])}</p>' if title else "")
                    + text.html(doc, shift=1, prefix=slug(module) + "-"))
        for d in found:
            if "heading" in d:
                body.append(text.html(d["heading"], shift=0, prefix=slug(module) + "-"))
                continue
            href = f'{blob}{path}#L{d["line"]}'
            body.append(f'<article class="decl" id="{esc(d["name"])}"><div class="lean"><pre><code>{code.html(d["code"], d["name"])}</code></pre></div>'
                        f'<div class="about"><div>{text.html(d["doc"], shift=3) if d["doc"] else ""}</div><a class="source" href="{href}" aria-label="Source of {esc(d["name"])}">source</a></div></article>')
        body.append("</section>")
    nav = (f'<nav class="side" aria-label="Modules"><a class="home" href="/">moenarch-research</a><p><a href="/{repo}/">{esc(repo)}: tour</a></p>'
           f'<ol>{"".join(toc)}</ol><p><a href="{source}">Source on GitHub</a></p></nav>')
    head = (f'<header><h1>{esc(repo)}: definitions and theorems</h1><p class="lead">Every public definition and theorem, with its statement. '
            f'Proofs are in the source. Implicit variables declared at the top of a section are not repeated here.</p></header>')
    (out / "reference").mkdir(exist_ok=True)
    (out / "reference" / "index.html").write_text(page(f"{repo}: definitions and theorems", f"The definitions and theorems of the Lean library {repo}.",
        f'<div class="layout reference">{nav}<main id="main">{head}{"".join(body)}</main></div>'))


# ---------------------------------------------------------------- the start page


def home(entry):
    """The page of a library, or its repository as long as it has no page."""
    return f'/{entry["repo"]}/' if entry.get("page") else f'https://github.com/{ORG}/{entry["repo"]}'


def hub(out):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    data = json.loads((HERE / "libraries.json").read_text())
    md = MarkdownIt()
    groups = "".join(
        f'<section><h2 id="{slug(g["title"])}">{esc(g["title"])}</h2><p>{esc(g["about"])}</p><ul class="libraries">'
        + "".join(f'<li><a href="{home(x)}">{esc(x["repo"])}</a> {md.renderInline(x["about"])}</li>' for x in g["libraries"])
        + "</ul></section>" for g in data["groups"])
    toc = "".join(f'<li><a href="#{slug(g["title"])}">{esc(g["title"])}</a></li>' for g in data["groups"])
    nav = f'<nav class="side" aria-label="Contents"><a class="home" href="/">moenarch-research</a><ol>{toc}</ol><p><a href="https://github.com/{ORG}">On GitHub</a></p></nav>'
    head = f'<header><h1>{esc(data["title"])}</h1>{"".join(f"<p class=lead>{md.renderInline(p)}</p>" for p in data["intro"])}</header>'
    (out / "index.html").write_text(page(f"{ORG}: {data['title']}", re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", data["intro"][0]), f'<div class="layout">{nav}<main id="main">{head}{groups}{md.render(data["outro"])}</main></div>'))
    for name in ("style.css", "icon.svg"):
        shutil.copy(HERE / name, out / name)


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="what", required=True)
    one = sub.add_parser("library")
    one.add_argument("dir")
    one.add_argument("out")
    one.add_argument("--commit")
    start = sub.add_parser("hub")
    start.add_argument("out")
    args = parser.parse_args()
    if args.what == "hub":
        hub(args.out)
    else:
        commit = args.commit or subprocess.check_output(["git", "-C", args.dir, "rev-parse", "HEAD"], text=True).strip()
        library(args.dir, args.out, commit)


if __name__ == "__main__":
    sys.exit(main())
