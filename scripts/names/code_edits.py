"""The changes to code that builds or reads names, applied to files that `rename.py` has already renamed.

`code-edits.diff` holds them as an ordinary diff.  A hunk is found by its text, not by its line number; one whose old
text is not there exactly once is reported, to be done by hand, unless its new text is there already.
"""
from __future__ import annotations

import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def hunks(diff: str):
    """(file, old text, new text) of each hunk."""
    path, old, new = None, None, None
    for line in [*diff.splitlines(keepends=True), "@@"]:
        if line.startswith(("@@", "diff --git")):
            if old is not None:
                yield path, "".join(old), "".join(new)
            old, new = ([], []) if line.startswith("@@") else (None, None)
        elif old is None:
            if line.startswith("+++ b/"):
                path = line[6:].rstrip("\n")
        else:
            if line[0] in " -":
                old.append(line[1:])
            if line[0] in " +":
                new.append(line[1:])


def applied(text: str, old: str, new: str) -> str | None:
    """The text with the hunk, which may be there already; None if its place is not clear."""
    if old in new and new in text:   # lines were only added
        return text
    if text.count(old) == 1:
        return text.replace(old, new)
    return text if new in text else None


def apply(root: Path) -> list[str]:
    problems = []
    for path, old, new in hunks((HERE / "code-edits.diff").read_text(encoding="utf-8")):
        file = root / path
        text = file.read_text(encoding="utf-8") if file.exists() else ""
        if (now := applied(text, old, new)) is not None:
            if now != text:
                file.write_text(now, encoding="utf-8")
        else:
            problems.append(f"{path}: not changed, do it by hand:\n{old}")
    if root != HERE.parent.parent:   # what the changed scripts use
        shutil.copyfile(HERE.parent / "rule_names.py", root / "scripts" / "rule_names.py")
        shutil.copytree(HERE, root / "scripts" / "names", dirs_exist_ok=True, ignore=shutil.ignore_patterns("__pycache__"))
        shutil.copytree(HERE.parent.parent / "data/names", root / "data/names", dirs_exist_ok=True)
    layout = root / "scripts/work/fixtures/layout-v2.tsv"
    if layout.exists():   # it has rules that the real layout no longer has, some of them twice
        rows = [re.sub(r"^integration\.\S+(?=(?:\t[^\t]*){3}\tOSR\.Rubi\.(rubi\w+)\t)", r"integration.\1", r)
                for r in layout.read_text(encoding="utf-8").splitlines()]
        layout.write_text("\n".join({r.split("\t")[0]: r for r in reversed(rows)}[k] for k in dict.fromkeys(
            r.split("\t")[0] for r in rows)) + "\n", encoding="utf-8")
    subprocess.run([sys.executable, "scripts/lemma_index.py"], cwd=root, check=True)   # docs/shared-lemmas.md
    return problems
