"""Build modules with the tool that OSR_BUILDER names: loial (default) or lake.

`just` sets OSR_LOIAL to the pinned version.  Without it, `loial` on PATH counts.  Lake is still used for the exporter
(OSRExport and OSRText, which hold no proofs of rules) and the few tests that run it, because they load machine code,
which Loial doesn't link.  Lake takes the modules that Loial has built as they are.
"""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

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
    return subprocess.run(command(modules), cwd=ROOT, text=True, **options)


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
