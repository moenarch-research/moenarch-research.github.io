"""Move a library to another version of Lean and of Mathlib, which have the same version numbers.

    python upgrade.py <folder> <version> [--try]

Changes `lean-toolchain`, the revision of Mathlib in `lakefile.toml`, and the versions in the README. Then
run `lake update` in the folder. With `--try` it only prepares a build with the new version: a library that
gets Mathlib through another library of ours is given its own entry for Mathlib. It comes last, because Lake prefers the versions of the last entry.
"""
import re
import sys
from pathlib import Path

VERSION = r"v4\.\d+\.\d+(?:-rc\d+)?"
MATHLIB = '[[require]]\nname = "mathlib"\nscope = "leanprover-community"\nrev = "{}"\n'
OWN = re.compile(r'^git = "https://github\.com/moenarch-research/', re.M)


def lakefile(text, version, trial):
    parts = re.split(r"(?m)^(?=\[)", text)
    mathlib = [i for i, p in enumerate(parts) if p.startswith("[[require]]") and '\nname = "mathlib"\n' in p]
    if mathlib:
        i, = mathlib
        parts[i], n = re.subn(rf'(?m)^rev = "{VERSION}"$', f'rev = "{version}"', parts[i])
        if n != 1:
            raise ValueError("the entry for Mathlib has no version")
        return "".join(parts)
    if not OWN.search(text):
        raise ValueError("the library uses neither Mathlib nor a library of ours")
    if not trial:
        raise ValueError("release the library it depends on first, and enter that release in lakefile.toml")
    last = max(i for i, p in enumerate(parts) if p.startswith("[[require]]"))
    return "".join(parts[:last + 1]) + MATHLIB.format(version) + "\n" + "".join(parts[last + 1:])


def readme(text, version):
    text = re.sub(rf"Lean {VERSION[1:]} and Mathlib {VERSION}", f"Lean {version[1:]} and Mathlib {version}", text)
    return text


def main(folder, version, *options):
    if not re.fullmatch(VERSION, version) or not set(options) <= {"--try"}:
        sys.exit(__doc__)
    folder, trial = Path(folder), "--try" in options
    path = folder / "lakefile.toml"
    path.write_text(lakefile(path.read_text(encoding="utf-8"), version, trial), encoding="utf-8")
    (folder / "lean-toolchain").write_text(f"leanprover/lean4:{version}\n", encoding="utf-8")
    if not trial:
        path = folder / "README.md"
        path.write_text(readme(path.read_text(encoding="utf-8"), version), encoding="utf-8")


if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    main(*sys.argv[1:])
