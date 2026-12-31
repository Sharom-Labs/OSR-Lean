"""Build modules with the tool that OSR_BUILDER names: loial (default) or lake.

`just` sets OSR_LOIAL to the pinned version.  Without it, `loial` on PATH counts.  Lake is still used for the exporter
(OSRExport and OSRText, which hold no proofs of rules) and the few tests that run it, because they load machine code,
which Loial doesn't link.  Lake takes the modules that Loial has built as they are.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent.parent


def tool() -> str:
    name = os.environ.get("OSR_BUILDER") or "loial"
    if name not in ("loial", "lake"):
        sys.exit(f"OSR_BUILDER is '{name}', but it has to be loial or lake")
    return name


def loial() -> str:
    path = os.environ.get("OSR_LOIAL")
    if path and Path(path).exists():
        return path
    if found := shutil.which("loial"):
        return found
    sys.exit("Loial isn't installed: run just setup-loial, or set OSR_BUILDER=lake")


def environment() -> dict[str, str]:
    """For Loial: without the setting that only Lake needs (see `build`).  Loial starts one server for each set of Lake's
    variables, and a server keeps up to two copies of Mathlib in memory; so all commands should have the same ones."""
    return {k: v for k, v in os.environ.items() if k != "LAKE_ARTIFACT_CACHE"}


def file_of(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def command(modules: list[str] | None) -> list[str]:
    """The command that builds these modules, or with None all of OSR, and what they import."""
    if tool() == "lake":
        launcher = [found] if (found := shutil.which("one-lean")) else []
        return [*launcher, "lake", "build", "--log-level=error", *(["OSR"] if modules is None else modules)]
    return [loial(), "build", *([] if modules is None else map(file_of, modules))]


def build(modules: list[str] | None, **options) -> subprocess.CompletedProcess:
    if tool() == "loial":
        # Lake must not copy what Loial builds into its cache, which other checkouts share.
        os.environ["LAKE_ARTIFACT_CACHE"] = "false"
        options = {"env": environment(), **options}
    return subprocess.run(command(modules), cwd=ROOT, text=True, **options)


class Answer(NamedTuple):
    """What Lean says about a file: the errors as `FILE:LINE:COLUMN: error: TEXT`."""
    ok: bool
    errors: list[str]
    why: str = ""  # why the file was not checked
    lines: list[tuple[int, str]] = []  # the errors as (line, text)
    gaps: bool = False  # it is not ok, but only because of `sorry` or an axiom


def check(texts: dict[str, str]) -> dict[str, Answer]:
    """Check Lean texts that are not files of the project, name -> text.  Their OSR imports have to be built.

    Loial does it, in a process that has Mathlib in memory already, and within the limit on cores that counts for all that it
    runs.  It wants files of a library, so the texts are in OSRTest/Generated, which git ignores, while it checks them.
    The same text with the same imports is not run again."""
    folder = ROOT / "OSRTest" / "Generated"
    folder.mkdir(parents=True, exist_ok=True)
    paths = {name: folder / f"{name}.lean" for name in texts}
    try:
        for name, path in paths.items():
            path.write_text(texts[name], encoding="utf-8")
        if tool() == "lake":
            out = {}
            for name, path in paths.items():
                done = lean(path, stdout=subprocess.PIPE)
                errors = [b for b in re.split(r"\n(?=\S+:\d+:\d+: )", done.stdout) if ": error" in b]
                out[name] = Answer(done.returncode == 0, errors, "" if errors or done.returncode == 0 else done.stdout)
            return out
        found = checked([*paths.values()])
        return {name: found[path] for name, path in paths.items()}
    finally:
        for path in paths.values():
            path.unlink(missing_ok=True)
        if not any(folder.iterdir()):
            folder.rmdir()


def checked(files: list[Path], *options: str) -> dict[Path, Answer]:
    """What `loial check` says about files of the project.  It runs their texts and replays no recorded proofs."""
    done = subprocess.run([loial(), "check", "--json", *options, *map(str, files)], cwd=ROOT, env=environment(),
                          stdout=subprocess.PIPE, text=True)
    try:
        answers = {(ROOT / f["file"]).resolve(): f for f in json.loads(done.stdout)["files"]}
    except (ValueError, KeyError):
        sys.exit(f"loial check did not finish: {done.stdout[-1500:]}")
    out = {}
    for path in files:
        if (f := answers.get(path.resolve())) is None:
            out[path] = Answer(False, [], "Loial says nothing about it")
            continue
        wrong = [m for m in f["messages"] if m["severity"] == "error"]
        good = f["result"] in ("checked", "accepted")
        out[path] = Answer(good, [f"{m['file']}:{m['line']}:{m['column']}: error: {m['text']}" for m in wrong],
                           "" if good or wrong else f["reason"] or f["result"],
                           [(m["line"], m["text"]) for m in wrong], not good and not wrong and bool(f["unproved"]))
    return out


class Compiled(NamedTuple):
    """What `loial build` says about a file."""
    errors: list[tuple[int, str]]  # (line, text), of the file or, with line 0, of what it imports; none if it is built
    rejected: list[str]  # the modules that have errors themselves


def compile_files(files: list[Path]) -> dict[Path, Compiled]:
    """Build files of the project and what they import.  `sorry` is no error here."""
    os.environ["LAKE_ARTIFACT_CACHE"] = "false"  # as in `build`
    done = subprocess.run([loial(), "build", "--json", *map(str, files)], cwd=ROOT, env=environment(), capture_output=True, text=True)
    if not done.stdout.startswith("{"):  # an import that is no file, for example
        if len(files) > 1:
            return {f: found for one in files for f, found in compile_files([one]).items()}
        return {files[0]: Compiled([(0, done.stderr.strip()[-1500:] or f"loial stopped with exit code {done.returncode}")], [])}
    answer, waiting = json.loads(done.stdout), set()
    waiting.update(answer["waiting"])
    failed = {}
    for u in answer["unfinished"]:
        failed[u["module"]] = [(m["pos"]["line"], m["data"]) for m in u["messages"] if m["severity"] == "error"] or [(0, str(u["reason"]))]
    out = {}
    for f in files:
        module = ".".join(f.resolve().relative_to(ROOT.resolve()).with_suffix("").parts)
        errors = failed.get(module, [])
        if module in waiting:
            errors = [(0, f"{m} is not built: {text}") for m, found in failed.items() for _, text in found[:1]]
        out[f] = Compiled(errors, sorted(failed) if errors else [])
    return out


def admission() -> list[str]:
    """Wait until the machine has room for one more Lean process, if `one-lean` is there to say so.  For the few that
    don't run under Loial."""
    return [found, "--admit-only"] if (found := shutil.which("one-lean")) else []


def lean(path: Path, **options) -> subprocess.CompletedProcess:
    """Run Lean on a file outside the library whose imports are built.  `lake lean` first reads the whole project again
    and repeats the stored messages, but only it sees modules that Lake keeps only in its artifact cache."""
    import check_file  # it reads the options from lakefile.toml
    import export
    launcher = shutil.which("one-lean")
    if tool() == "lake" or not (paths := check_file.lean_path()):
        return subprocess.run([*([launcher] if launcher else []), "lake", "lean", str(path)], cwd=ROOT, text=True, **options)
    # The machine code of OSRText: without it Lean interprets those modules, which takes several times as long.
    native = export.text_library() if "OSRExport" in path.read_text(encoding="utf-8") else []
    return subprocess.run([*([launcher, "--admit-only"] if launcher else []), "lean", *check_file.options(), *native, str(path)],
                          cwd=ROOT, text=True, env={**os.environ, "LEAN_PATH": paths}, **options)


def imports(module: str, seen: set[str]) -> set[str]:
    """The modules of the tests and of the exporter that a module imports, also indirectly."""
    text = (ROOT / file_of(module)).read_text(encoding="utf-8")
    for name in re.findall(r"^(?:(?:public|meta|private) )*import (?:all )?(\S+)", text, re.M):
        if name.startswith(("OSRTest", "OSRExport", "OSRText")) and name not in seen:
            seen.add(name)
            imports(name, seen)
    return seen


def tests() -> tuple[list[str], list[str]]:
    """The test modules: those that prove something, and those that run the compiled exporter, which only Lake can."""
    found = sorted(".".join(f.relative_to(ROOT).with_suffix("").parts) for f in (ROOT / "OSRTest").rglob("*.lean"))
    linked = [m for m in found if any(i.startswith("OSRText") for i in imports(m, set()))]
    return [m for m in found if m not in linked], linked


def build_tests() -> int:
    """Build the exporter and all tests."""
    proofs, linked = tests()
    return (build(proofs).returncode
            or subprocess.run(["lake", "build", "--log-level=error", "OSRExport", *linked], cwd=ROOT).returncode)
