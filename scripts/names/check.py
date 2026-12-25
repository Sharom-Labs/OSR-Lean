#!/usr/bin/env python3
"""Check that names have Mathlib's capitalization: `check.py --all`, or `check.py FILE...`.

First from the text: folders, files, namespaces, and what the text shows of the declarations.  Then, unless `--text`,
Lean looks at the compiled declarations (`CheckNames.lean`), which decides the rest.  The files have to be built.
"""
from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import sys
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE))
import style  # noqa: E402
from lean_source import SCOPE, Source, conclusion, signature  # noqa: E402

TOPS = ("OSR", "OSRExport", "OSRTest")
NOT_OURS = "OSR/ThirdParty/"   # keeps the names of its author
SORT = re.compile(r"(?:.*→\s*)?(?:Prop|Type|Sort)\b[^→]*$", re.S)


def kind(source: Source, d) -> str | None:
    """theorem, type, or value; None where only Lean can say."""
    if d.kind in ("theorem", "lemma"):
        return "theorem"
    if d.kind in ("structure", "class", "class inductive", "inductive"):
        return "type"
    if d.kind == "instance":
        return None
    written = conclusion(" ".join(signature(source, d).split()))[1].strip()
    if not written:
        return None
    if SORT.fullmatch(written):
        return "type"
    # the type may be a proposition, or the name of a type of propositions
    return "value" if re.match(r"(?:List|String|Bool|Nat|Int|Option|Expr|CalculusRule|HeadSemantics|[ℝℂℕℤ𝕜])\b", written) else None


def text_problems(path: str, text: str) -> list[tuple[int, str]]:
    """(line, what is wrong) for a file, as far as its text shows it."""
    out = [(1, f"the folder or file {part}: {p}") for part in path.removesuffix(".lean").split("/")
           if (p := style.problem("space", part, ()))]
    source = Source(text)
    line = lambda at: text.count("\n", 0, at) + 1  # noqa: E731
    names = {d.name for d in source.declarations}
    for m in SCOPE.finditer(source.code):
        if m.group(1) == "namespace" and m.group(2):
            whole = ".".join(x for x in (source.context(m.start())[0], m.group(2)) if x)
            for part in m.group(2).removeprefix("_root_.").split("."):
                if (p := style.problem("space", part, ())) and whole not in names and part[:1].isupper():
                    out.append((line(m.start()), f"the namespace {part}: {p}"))
    for d in source.declarations:
        last = d.name.rpartition(".")[2]
        k = kind(source, d)
        if k == "theorem":   # which definitions exist, Lean knows; none starts with a capital in a theorem's name
            wrong = [w for w in style.DIGITS.sub("", last).split("_")
                     if w[:1].isupper() and w.rstrip("'") not in style.AS_WRITTEN]
            p = style.problem(k, wrong[0], ()) if wrong else None
        else:
            p = style.problem(k, last, ()) if k else None
        if p:
            out.append((line(d.at), f"{d.name}: {p}"))
    return out


def lean_text(modules: list[str]) -> str:
    # A Lean list literal nests one constructor per element; split large module lists before elaboration.
    chunks = [", ".join(f"`{m}" for m in modules[i:i + 128]) for i in range(0, len(modules), 128)]
    names = ",\n".join(f"[{chunk}]" for chunk in chunks)
    return ((HERE / "CheckNames.lean").read_text(encoding="utf-8")
            .replace("{imports}", "\n".join(f"import {m}" for m in modules), 1)
            .replace("[{modules}]", f"(List.flatten [{names}])", 1))


UNKNOWN = re.compile(r": error: (\S+): `(\S+)` is not the name of a definition")
UNKNOWN_NAMESPACE = re.compile(
    r": error: \S+: the namespace (\S+) is not in PascalCase, and there is no declaration with that name"
)


@cache
def anywhere(root: Path = ROOT) -> tuple[set[str], set[str]]:
    """Names used in theorem names, and full declaration names for checking namespaces."""
    sources = (Source(p.read_text(encoding="utf-8")) for top in TOPS for p in (root / top).rglob("*.lean"))
    declarations = [d for s in sources for d in s.declarations]
    short = style.constants(d.name.rpartition(".")[2] for d in declarations if d.kind not in ("theorem", "lemma"))
    return short, {d.name for d in declarations}


def wrong(output: str, definitions) -> list[str]:
    """Keep real diagnostics even when an isolated test does not import the declaration that a name refers to."""
    known = None
    out = []
    for block in re.split(r"\n(?=\S+:\d+:\d+: )", output):
        if ": error" not in block:
            continue
        missing, namespace = UNKNOWN.search(block), UNKNOWN_NAMESPACE.search(block)
        if missing or namespace:
            known = definitions() if known is None else known
            if missing and {missing.group(2), missing.group(2).rstrip("'")} & known[0]:
                continue
            if namespace and namespace.group(1) in known[1]:
                continue
        out.append(block.strip())
    return out


def lean_check(files: list[str]) -> bool:
    """Whether Lean finds the names in these files right.  Tests may repeat each other's names, so each is alone."""
    modules = [f.removesuffix(".lean").replace("/", ".") for f in files]
    groups = [[m for m in modules if not m.startswith("OSRTest.")], *([m] for m in modules if m.startswith("OSRTest."))]
    launcher = [found] if (found := shutil.which("one-lean")) else []
    good = True
    for group in filter(None, groups):
        path = ROOT / ".lake" / "build" / "check_names.lean"
        path.write_text(lean_text(group), encoding="utf-8")
        done = subprocess.run([*launcher, "lake", "lean", str(path)], cwd=ROOT, stdout=subprocess.PIPE, text=True)
        found = wrong(done.stdout, anywhere)
        # without `names checked`, Lean did not get as far as the names
        if found or "names checked" not in done.stdout:
            print("\n".join(found) or done.stdout)
            good = False
    return good


def check_text(files: list[str]) -> bool:
    found = [(f, *x) for f in files for x in text_problems(f, (ROOT / f).read_text(encoding="utf-8"))]
    for f, n, p in found:
        print(f"  {f}:{n}: {p}")
    return not found


def ours(path: str) -> bool:
    return (path.endswith(".lean") and path.split("/")[0] in TOPS and not path.startswith((NOT_OURS, "OSR/Generated/"))
            and not path.rpartition("/")[2].startswith("."))


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("files", nargs="*")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--text", action="store_true", help="only what the text shows; needs no build")
    a = ap.parse_args(argv)
    if a.all == bool(a.files):
        ap.error("name files, or --all")
    files = a.files or sorted(str(p.relative_to(ROOT)) for top in TOPS for p in (ROOT / top).rglob("*.lean"))
    files = [f for f in files if ours(f)]
    if not check_text(files) or not (a.text or lean_check(files)):
        print("FAILED: names (CONTRIBUTING.md, \"Names\")")
        return 1
    print(f"names: {len(files)} files are right")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
