# moenarch-research.github.io

The web pages of the [moenarch-research](https://github.com/moenarch-research) Lean libraries: the start page, and the generator that every library uses for its own page.

## How a library gets its page

1. The file `<Lib>Test/Tour.lean` contains the text and the examples. `lake test` compiles it, so an example on the page cannot break unnoticed.
2. The workflow `.github/workflows/pages.yml` of the library calls [`library-pages.yml`](.github/workflows/library-pages.yml) here. A pull request only builds the page. A push to `main` also deploys it.
3. The library has an entry in [`libraries.json`](libraries.json), with `"page": true` once its page is live. It appears on the start page, with links to its neighbours.

The sections Use, Scope, Related work, References and Checks come from the README of the library. The page with all definitions and theorems is read from the source files.

## Writing a tour

* `/-! … -/` is text in Markdown. `#` begins a section.
* `/-- … -/` before an `example`, `theorem` or `def` is shown above the code.
* Everything before the first `/-! … -/`, the lines `namespace …` and `end …`, and ordinary comments are left out.
* Proofs of more than five lines are folded.
* `/-- info: … -/ #guard_msgs in #eval …` shows the command with its answer. Lean checks the answer.
* Names of the library become links, in code and in `` `backticks` ``.
* `![what it shows](docs/name.svg)` on a line of its own puts a drawing into the page. Its colours can be the variables of [`style.css`](style.css), such as `var(--accent)`. The style sheet sets the font, the colour and the centring of text in it; to change these for one text, use an inline `style`, not an attribute.
* A block with the language `figure` draws a graph:

```
w0 (0,0) "0" "not p"
w1 (1,0) "1" "p" .accent
w0 -> w1 "sees"
w0 -> w0
w0 -- w1 .dashed .curve
caption: Text in Markdown.
```

A node has a place on a grid, a label, a note below it, and a class: `accent`, `mark` or `plain`. Edges are `->`, `<->` or `--`, with the classes `dashed`, `accent`, `mark` and `curve`.

## Try it locally

```sh
pip install -r requirements.txt
python -m unittest
python pages.py hub site
python pages.py library ../modal-logic site/modal-logic
python -m http.server -d site
```

## Licence

[Apache 2.0](LICENSE)
