#!/usr/bin/env python3
"""Check Lean files that somebody is working on (`just check-file FILE...`).

    python3 scripts/check_file.py FILE... [options of `loial check`]

`loial check` does it: Mathlib and the imports stay in memory between runs, a file that is checked again runs from
the first changed command on, and imports that are older than their sources are checked first.  It rejects `sorry` and
axioms that aren't allowed (`loial.toml`), and it writes nothing.

A file outside the library, such as a scratch file under `.scratch/`, is checked as a copy in OSRTest/Generated, which
git ignores, because Loial wants files of a library.  With OSR_BUILDER=lake, `lake lean` checks the files.

The other functions here say which compiled files belong to their sources; scripts/fix_imports.py uses them.
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import aggregate  # noqa: E402
from export import BUILD, lean_path  # noqa: E402
from export_parts import imports_of  # noqa: E402

LIBRARIES = ("OSR", "OSRTest")
STAMPS = ROOT / ".lake" / "check-file.json"  # what scripts/fix_imports.py has found up to date
COPIES = ROOT / "OSRTest" / "Generated"


def sources() -> dict[str, Path]:
    mods = {}
    for lib in LIBRARIES:
        if (ROOT / f"{lib}.lean").exists():
            mods[lib] = ROOT / f"{lib}.lean"
        for p in (ROOT / lib).rglob("*.lean"):
            mods[aggregate.module_name(p)] = p
    return mods


def stamp(p: Path) -> list[int]:
    st = p.stat()
    return [st.st_size, st.st_mtime_ns]


def closure(file: Path, mods: dict[str, Path]) -> list[str]:
    """The OSR and OSRTest modules the file imports, directly or not."""
    seen, stack = set(), [i for i in imports_of(file) if i in mods]
    while stack:
        m = stack.pop()
        if m not in seen:
            seen.add(m)
            stack += [i for i in imports_of(mods[m]) if i in mods]
    return sorted(seen)


def stale(deps: list[str], mods: dict[str, Path], known: dict[str, list[int]]) -> list[str]:
    """The modules of `deps` with no compiled file, or with one older than their source that
    the builder did not find up to date at the source's current size and modification time."""
    out = []
    for m in deps:
        olean = BUILD / Path(*m.split(".")).with_suffix(".olean")
        if not olean.exists():
            out.append(m)
        elif olean.stat().st_mtime_ns < mods[m].stat().st_mtime_ns and \
                known.get(str(mods[m])) != stamp(mods[m]):
            out.append(m)
    return out


def main(argv: list[str]) -> int:
    import builder  # noqa: PLC0415 - it imports this module
    files, options = [Path(a).resolve() for a in argv if a.endswith(".lean")], [a for a in argv if not a.endswith(".lean")]
    if not files or {"-h", "--help"} & set(options):
        print(__doc__, file=sys.stderr)
        return 2
    if missing := [f for f in files if not f.is_file()]:
        print(f"check-file: no such file: {missing[0]}", file=sys.stderr)
        return 2
    if builder.tool() == "lake":
        return max(subprocess.run(["lake", "lean", str(f)], cwd=ROOT).returncode for f in files)
    copies = {f: COPIES / f"Scratch_{re.sub(r'\W', '_', f.stem)}.lean" for f in files
              if not (f.is_relative_to(ROOT) and f.relative_to(ROOT).parts[0] in LIBRARIES)}
    try:
        for f, copy in copies.items():
            copy.parent.mkdir(parents=True, exist_ok=True)
            copy.write_text(f.read_text(encoding="utf-8"), encoding="utf-8")
        done = subprocess.run([builder.loial(), "check", *options, *(str(copies.get(f, f)) for f in files)], cwd=ROOT,
                              env=builder.environment(), stdout=subprocess.PIPE if copies else None, text=True)
    finally:
        for copy in copies.values():
            copy.unlink(missing_ok=True)
    if copies:
        text = done.stdout
        for f, copy in copies.items():
            text = text.replace(str(copy.relative_to(ROOT)), str(f.relative_to(ROOT) if f.is_relative_to(ROOT) else f))
        print(text, end="")
    return done.returncode


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
