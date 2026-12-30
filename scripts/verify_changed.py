#!/usr/bin/env python3
"""Verify a change against a base revision, rechecking only what changed (`just verify-changed`).

    python3 scripts/verify_changed.py [BASE] [--out DIR] [--replay] [--replay-since REV]

BASE defaults to `sharom/main`; if that ref does not exist, the `main` branch of a remote that
points at Sharom-Labs/OSR-Lean is used.  The change is everything between the merge base of
BASE and HEAD and the working tree, untracked files included.  Steps, each of which must pass:

1. scan the added lines of changed Lean files for what a proof must not use (`FORBIDDEN`), such as `sorry`,
   `axiom`, and `native_decide`;
2. write the generated module lists (`scripts/aggregate.py`) and build `OSR`, `OSRTest`, and `OSRExport`
   (the tests run at elaboration); Lake rebuilds only modules whose inputs changed;
3. only with `--replay`: replay the changed OSR modules with `leanchecker`, `OSR_CHECK_JOBS` at
   a time (default 1; each replay needs about 3 GB), plus the generated module list when
   it changed (`--replay-since REV`, which implies `--replay`, replays only what changed
   since REV); the export (4) runs beside the replays.  Compiling a module already checks it in
   the kernel; the replay is a second, independent check;
4. export to DIR (default `generated`) with `scripts/export.py`, which audits the
   theorems of every section that changed, or whose imports did, and reuses the other sections' parts
   (scripts/export_parts.py);
5. validate the export against the interchange schemas;
6. look for an instance of every rule that is new or changed (`scripts/check_instances.py`).
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import builder

ROOT = Path(__file__).resolve().parent.parent
# What a proof must not use: a missing proof, an axiom, or something that Lean's kernel does not see
# (other code for a declaration, a declaration that is added to the environment directly).
FORBIDDEN = re.compile(
    r"\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bimplemented_by\b|\bcsimp\b|\bextern\b|\bunsafe\b"
    r"|\bskipKernelTC\b|\baddDecl\w*|\bmodifyEnv\b|\bsetEnv\b|\bofReduceBool\b|\btrustCompiler\b")
SCHEMA_FILES = ["trigonometry", "algebra", "logic", "calculus", "integration"]
# Changing one of these changes the generated module list.


def run(cmd: list[str], **kw) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=ROOT, text=True, **kw)


def git(*args: str) -> str:
    return run(["git", *args], capture_output=True, check=True).stdout


def resolve_base(base: str, explicit: bool) -> str:
    def exists(ref: str) -> bool:
        return run(["git", "rev-parse", "--verify", "--quiet", ref + "^{commit}"],
                   capture_output=True).returncode == 0

    if exists(base):
        return base
    if not explicit:
        for line in git("remote", "-v").splitlines():
            name, url = line.split()[:2]
            ref = f"{name}/main"
            if re.search(r"Sharom-Labs/OSR-Lean(\.git)?$", url) and exists(ref):
                return ref
    sys.exit(f"no revision {base}; run `git branch -r`, then pass your main ref, "
             "for example `just verify-changed origin/main` (or `just check-mine origin/main`)")


def files_at(revision: str, files) -> dict[str, str]:
    """The texts of these files at a revision, all with one git process.  A file that it doesn't have is an error."""
    files = list(files)
    if not files:
        return {}
    out = subprocess.run(["git", "cat-file", "--batch"], cwd=ROOT, capture_output=True, check=True,
                         input="".join(f"{revision}:{f}\n" for f in files).encode()).stdout
    texts, at = {}, 0
    for f in files:
        end = out.index(b"\n", at)
        kind = out[at:end].split()[-2:]
        if len(kind) != 2 or kind[0] != b"blob":
            raise FileNotFoundError(f"{f} is not in {revision}")
        size = int(kind[1])
        # like `git show` with text=True, which reads every end of a line as \n
        texts[f] = out[end + 1:end + 1 + size].decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
        at = end + 1 + size + 1
    return texts


def changed_files(base: str) -> list[str]:
    merge_base = git("merge-base", base, "HEAD").strip()
    tracked = git("diff", "--name-only", "--diff-filter=d", merge_base).split()
    untracked = git("ls-files", "--others", "--exclude-standard").split()
    return sorted(set(tracked) | set(untracked))


def added_lines(base: str, paths: list[str]) -> dict[str, list[tuple[int, str]]]:
    """For each path, the lines that are new since the merge base (all lines of an untracked file)."""
    if not paths:
        return {}
    merge_base = git("merge-base", base, "HEAD").strip()
    tracked = set(git("ls-files", "-z", "--", *paths).split("\0"))
    out = {p: [] if p in tracked else list(enumerate((ROOT / p).read_text(encoding="utf-8").split("\n"), 1)) for p in paths}
    changed = [p for p in paths if p in tracked]
    path, n, left = None, 0, 0
    for line in (git("-c", "core.quotepath=false", "diff", "--no-ext-diff", "--no-renames", "--no-color", "--no-prefix",
                     "-U0", merge_base, "--", *changed).split("\n") if changed else ()):
        if left == 0 and line.startswith("diff --git "):
            path = None
        elif left == 0 and path is None and line.startswith("+++ "):
            path = line[4:].rstrip("\t")
        elif m := (re.match(r"@@ -\d+(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", line) if left == 0 else None):
            n, left = int(m[2]), int(m[1] or 1) + int(m[3] or 1)
        elif left and line[:1] in ("+", "-"):
            left -= 1
            if line[0] == "+":
                out[path].append((n, line[1:]))
                n += 1
    return out


TOKEN = re.compile(r"""(?P<open>/-)|(?P<line>--[^\n]*)|(?P<raw>\br(?P<hash>\#*)".*?"(?P=hash))"""
                   r"""|(?P<string>"(?:\\.|[^"\\])*")|(?P<char>'(?:\\.|[^'\\\n])')""", re.S)
BLOCK = re.compile(r"/-|-/")


def without_comments(text: str) -> str:
    """The text of a Lean file with its comments and doc comments left out; the lines keep their numbers.
    `/-`, `-/`, and `--` in a string start and end nothing."""
    out, at = [], 0
    while m := TOKEN.search(text, at):
        out.append(text[at:m.start()])
        end = m.end()
        if m["open"]:
            depth = 1
            while depth and (b := BLOCK.search(text, end)):
                depth, end = depth + (1 if b[0] == "/-" else -1), b.end()
            if depth:
                end = len(text)
        if m["open"] or m["line"]:
            out.append("\n" * text.count("\n", m.start(), end) or " ")
        else:
            out.append(m[0])
        at = end
    return "".join(out) + text[at:]


def forbidden(base: str, paths: list[str]) -> list[str]:
    """The added lines of Lean files with something that a proof must not use.  Comments don't count;
    where they begin and end is read from the whole file."""
    out = []
    for path, added in added_lines(base, paths).items():
        text = (ROOT / path).read_text(encoding="utf-8")
        if added and FORBIDDEN.search(text):  # leaving out the comments takes much longer than looking for a word
            code = without_comments(text).split("\n")
            out += [f"{path}:{n}: {line.strip()}" for n, line in added if FORBIDDEN.search(code[n - 1])]
    return out


def forbidden_after_renaming(base: str, path: str) -> list[str]:
    """For a change that renames the library, where every line looks new: a file may not use anything
    forbidden more often than the file that it was at BASE (`data/names/files.tsv`)."""
    names = ROOT / "data" / "names" / "files.tsv"
    before = {new: old for old, _, new in (line.partition("\t") for line in names.read_text().splitlines())}
    old = subprocess.run(["git", "show", f"{base}:{before.get(path, path)}"], cwd=ROOT,
                         capture_output=True, text=True, encoding="utf-8")

    def uses(text: str) -> Counter:
        return Counter(m[0].strip() for m in FORBIDDEN.finditer(without_comments(text)))
    more = uses((ROOT / path).read_text(encoding="utf-8")) - uses(old.stdout if old.returncode == 0 else "")
    return [f"{path}: {n} more `{word}` than before" for word, n in more.items()]


START = time.monotonic()


def step(title: str) -> None:
    elapsed = int(time.monotonic() - START)
    print(f"== [{elapsed // 60}m{elapsed % 60:02d}s] {title}", flush=True)


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("base", nargs="?")
    ap.add_argument("--out", default="generated")
    ap.add_argument("--replay", action="store_true",
                    help="also replay the changed modules with leanchecker")
    ap.add_argument("--replay-since", metavar="REV",
                    help="replay only modules changed since REV (default: BASE), e.g. a commit "
                         "whose modules were already replayed")
    ap.add_argument("--renamed", action="store_true",
                    help="for maintainers: the change renames the library, so compare what is "
                         "forbidden file by file instead of in the added lines")
    a = ap.parse_args(argv)
    out = a.out
    base = resolve_base(a.base or "sharom/main", explicit=a.base is not None)
    files = changed_files(base)
    # Library and test sources; scripts/Export.lean is trusted maintainer code and uses `unsafe`.
    lean = [f for f in files if f.endswith(".lean") and f.startswith(("OSR", "OSRTest/"))
            and not f.startswith(("OSR/Generated/", "OSRTest/Generated/")) and (ROOT / f).exists()]
    print(f"verify-changed: {len(files)} files changed since {base} ({len(lean)} Lean files)")

    step("forbidden tokens: file by file, after a renaming" if a.renamed else "forbidden tokens in added lines")
    bad = [x for f in lean for x in forbidden_after_renaming(base, f)] if a.renamed else forbidden(base, lean)
    if bad:
        print("\n".join(bad))
        print("FAILED: forbidden tokens")
        return 1

    step("generate and build OSR OSRTest")
    if run([sys.executable, "scripts/aggregate.py"]).returncode != 0:
        print("FAILED: scripts/aggregate.py")
        return 1
    if builder.build(None).returncode != 0 or builder.build_tests() != 0:
        print("FAILED: build")
        return 1

    replay_files = changed_files(resolve_base(a.replay_since, True)) if a.replay_since else files
    replay = [f for f in replay_files if f in lean]
    mods = sorted({".".join(Path(f).with_suffix("").parts) for f in replay if f.startswith("OSR/")})
    if not (a.replay or a.replay_since):
        mods = []
    jobs = max(1, int(os.environ.get("OSR_CHECK_JOBS", "1")))
    step(f"leanchecker on {len(mods)} changed modules ({jobs} at a time), export beside it"
         if mods else "export (no leanchecker replay; --replay adds it)")
    if Path(ROOT / out).exists():
        shutil.rmtree(ROOT / out)
    export = subprocess.Popen(
        [sys.executable, "scripts/export.py", out, "--built"],
        cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    def replay(m: str) -> tuple[str, int, str]:
        r = run(["lake", "env", "leanchecker", m], capture_output=True)
        return m, r.returncode, (r.stdout + r.stderr).strip()

    failed = []
    with ThreadPoolExecutor(jobs) as pool:
        for m, rc, log in pool.map(replay, mods):
            print(f"{'ok  ' if rc == 0 else 'FAIL'} {m}", flush=True)
            if rc != 0:
                failed.append(m)
                print(log[-2000:])
    export_log, _ = export.communicate()
    step("export")
    lines = export_log.strip().splitlines()
    print("\n".join(lines[-40:] if export.returncode else
                    [l for l in lines if l.startswith(("exported", "export:", "integration:",
                                                       "fractional powers:"))]))
    if failed:
        print(f"FAILED: leanchecker on {' '.join(failed)}")
        return 1
    if export.returncode != 0:
        print("FAILED: export")
        return 1

    step("validate")
    paths = [f"{out}/{name}.osr.json" for name in SCHEMA_FILES]
    paths.append(f"{out}/integration.fractional_powers.json")
    if run(["uv", "run", "-q", "--script", "scripts/validate.py", "schemas/ruleset.schema.json",
            *paths]).returncode:
        print("FAILED: validate")
        return 1
    step("every proof is about something: an instance of each new or changed rule")
    if run([sys.executable, "scripts/check_instances.py", out]).returncode:
        print("FAILED: scripts/check_instances.py")
        return 1
    step("passed")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
