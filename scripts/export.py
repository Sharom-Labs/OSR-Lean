#!/usr/bin/env python3
"""Audit the proofs and export the interchange JSON (`just export`).

    python3 scripts/export.py [OUT] [--built] [--full | --compare] [--interpreted]

OUT defaults to `generated`.  The Integration rules and the fractional-power records are not
listed anywhere: the exporter reads `data/layout-v2.tsv` (one row per rule, variants included)
and finds each rule's proofs by name in the row's proofs module (`OSRExport/Discovery.lean`).

The export is put together from parts, for each section one with its rules and one with the status of its proofs.  A
part is written again when anything that it depends on changed, and reused otherwise; `scripts/export_parts.py` says how
that is found out.  If nothing changed, Lean is not started; otherwise it imports only what the stale parts need.
`--full` ignores all stored parts.  The files are the same, byte for byte.  `--compare` checks that: it exports as usual,
then writes every part anew in another place, and compares all parts and files.  If one differs, a part was reused
wrongly: the export fails with the names of these parts, and forgets all stored parts.  Run it once a day and before
every release.

The exporter's code is the `OSRExport` library. This script builds it first; `--built` checks
that the caller's build is up to date without rebuilding it. What it does with
every node of the JSON is in `OSRText`, which imports core Lean only and is compiled to machine code; the
rest runs in Lean's interpreter, since compiling it would mean compiling Mathlib's C code.
`--interpreted` interprets `OSRText` too, with every part written anew: slower, with the same result
(`just determinism` compares the two).
`OSR_SOURCE_DIGEST`, if set, replaces the digest of `scripts/source-digest.sh`.
`OSR_EXPORT_STORE`, if set, is the folder for the parts, in place of `.lake/export-parts`; an empty folder gives a full
export.  Lean reads the request from `new` in it, and writes only there; it gets that folder as `OSR_OUT_DIR`.

While Lean starts for a whole export, a few threads read the compiled files of every package into the file cache:
the exporter imports nearly all of them, and right after a build, with little free memory,
Lean's own page-by-page reads of them took twice as long.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import threading
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import aggregate  # noqa: E402
import export_parts  # noqa: E402
from export_parts import Plan  # noqa: E402

BUILD = ROOT / ".lake" / "build" / "lib" / "lean"


def prefetch(dirs: list[Path]) -> None:
    """Read the compiled files under `dirs` once, so that Lean finds them in the file cache
    (daemon threads: an export that ends first does not wait for them)."""
    files = iter([p for d in dirs for p in d.rglob("*") if p.suffix in (".olean", ".private", ".ir")])
    lock = threading.Lock()

    def reader() -> None:
        while True:
            with lock:
                p = next(files, None)
            if p is None:
                return
            try:
                with open(p, "rb", buffering=0) as f:
                    while f.read(1 << 23):
                        pass
            except OSError:
                pass

    for _ in range(4):
        threading.Thread(target=reader, daemon=True).start()


def package_dirs() -> list[Path]:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    return [ROOT / ".lake" / "packages" / p["name"] / ".lake" / "build" / "lib" / "lean"
            for p in manifest["packages"]] + [BUILD]


def lean_path() -> str | None:
    """LEAN_PATH as `lake env` sets it (calling lean directly saves Lake's startup, about 4 s),
    or None if OSR or Mathlib is not built.  A package with no compiled modules (`Cli`, which
    only Mathlib's executables use) is left out: nothing the library imports is in it."""
    dirs = package_dirs()
    mathlib = ROOT / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean"
    if not (BUILD.is_dir() and mathlib.is_dir()):
        return None
    return os.pathsep.join(str(d) for d in dirs if d.is_dir())


def text_library() -> list[str]:
    """The option that loads the machine code of `OSRText`, which Lake builds with `OSRExport`.
    Without it Lean interprets those modules: slower, with the same result."""
    found = [p for p in (ROOT / ".lake" / "build" / "lib").glob("libOSR_OSRText.*")
             if p.suffix in (".dylib", ".so", ".dll")]
    if not found:
        print("export: OSRText is not compiled; Lean interprets it", flush=True)
    return [f"--load-dynlib={p}" for p in found[:1]]


def restore() -> bool:
    """Put the compiled files the exporter reads under `.lake/build`.  With a Lake artifact cache
    (`LAKE_ARTIFACT_CACHE`), a module taken from the cache has no files there: Lake copies them
    when asked to.  Without the cache, this builds the modules that are missing."""
    library = aggregate.osr_modules()
    library += [f"OSRExport.{f.stem}" for f in sorted((ROOT / "OSRExport").glob("*.lean"))]
    missing = [m for m in library if not (BUILD / Path(*m.split("."))).with_suffix(".olean").exists()]
    if not missing:
        return True
    print(f"export: {len(missing)} modules have no compiled files in .lake/build "
          f"({missing[0]}, ...): restoring or building them", flush=True)
    return subprocess.run(["lake", "-q", "build", *(missing if len(missing) < 500 else ["OSR", "OSRExport"])], cwd=ROOT,
                          env={**os.environ, "LAKE_RESTORE_ARTIFACTS": "true"}).returncode == 0


# With more modules than this to import, the exporter imports the whole library: 5.4 s of processor time, instead
# of 3 s for a few modules.
MANY = 600


class Exporter:
    """Runs `scripts/Export.lean` to write parts."""

    def __init__(self, plan: Plan, interpreted: bool):
        self.plan, self.store = plan, plan.store
        self.native = [] if interpreted else text_library()
        self.fetching = False

    def lean(self, lines: list[str], modules: set[str] | None) -> bool:
        """Run the exporter on a request; it imports `modules` (None: the whole library)."""
        request = self.new / "request"
        request.write_text("".join(line + "\n" for line in lines))
        script = (ROOT / "scripts" / "Export.lean").read_text(encoding="utf-8")
        whole = "import OSR.Generated.All\n"
        if modules is None:
            modules = set(self.plan.library)
            # It is a dependency of nothing; without it (`lake build` not run) import what it would.
            if (BUILD / "OSR" / "Generated" / "All.olean").exists():
                modules = {"OSR.Generated.All"}
        if script.count(whole) != 1:
            raise SystemExit("export: scripts/Export.lean does not begin with its import of the library")
        script = script.replace(whole, "".join(f"import {m}\n" for m in sorted(modules)))
        env = {**os.environ, "OSR_OUT_DIR": str(self.new),
               "OSR_SOURCE_DIGEST": export_parts.DIGEST_MARK}
        command = ["lake", "env", "lean", *self.native, "--stdin"]
        if path := lean_path():
            env["LEAN_PATH"] = path
            command = command[2:]
        return subprocess.run(command, cwd=ROOT, env=env, input=script, text=True).returncode == 0

    def write(self, parts: list[str], names: list[str], full: bool) -> bool:
        """Have the exporter write these parts, and what the modules `names` declare."""
        plan = self.plan
        self.new = self.store.path / "new"
        shutil.rmtree(self.new, ignore_errors=True)
        (self.new / "base").mkdir(parents=True)
        if full:
            # The conformance cases in the same run: the exporter finds the rules that they are rewritten with.
            parts = parts + ["cases/" + s.stated for s in plan.sections] + ["extras"]
        lines, files, modules = [], {}, set(names)
        if names:
            lines.append("\t".join(["names", str(self.new / "names"), *names]))
        by_kind: dict[str, list[str]] = {}
        for part in parts:
            by_kind.setdefault(part.split("/")[0], []).append(part)
        for kind in ("rules", "status", "cases"):
            for i, part in enumerate(by_kind.get(kind, [])):
                section = part.split("/", 1)[1]
                files[part] = self.new / f"{kind}.{i}"
                lines.append(f"{kind}\t{section}\t{files[part]}")
                modules |= plan.found_in[section]
        if "base" in by_kind:
            lines.append(f"base\t{self.new / 'base'}")
            modules |= plan.head_modules
        if "extras" in by_kind:
            files["extras"] = self.new / "extras"
            lines.append(f"extras\t{files['extras']}")
        if full:
            lines.append(f"engine-of-status\t{self.new / 'engine'}")
        elif "cases" in by_kind or "extras" in by_kind:
            rule_of = {i: r for s in plan.sections for i, r in zip(s.ids, s.rules)}
            lines.append("\t".join(["engine", *plan.engine_ids]))
            modules |= {m for i in plan.engine_ids for m in plan.rule_places[rule_of[i]]}
        whole = full or len(modules) > MANY
        what = ", ".join([f"{len(by_kind[k])} {k}" for k in ("rules", "status", "cases") if k in by_kind]
                         + [k for k in ("base", "tables", "extras") if k in by_kind]) or "no part"
        print(f"export: writing {what}; reading {len(names)} new modules "
              f"({'the whole library' if whole else f'{len(modules)} modules'} imported)", flush=True)
        if whole and len(plan.library) > MANY and not self.fetching:
            self.fetching = True
            threading.Thread(target=prefetch, args=([d for d in package_dirs() if d.is_dir()],), daemon=True).start()
        if not self.lean(lines, None if whole else modules):
            # A rule can need a module that only the whole library has; if not, this gives the error of a full export.
            if whole:
                return False
            print("export: again with the whole library", flush=True)
            whole = True
            if not self.lean(lines, None):
                return False
        plan.check_unchanged()
        if names:
            for record in (self.new / "names").read_bytes().split(export_parts.RECORD):
                m, imports, found = record.decode().split("\x1f")
                plan.names[m] = {"key": plan.name_keys[m], "imports": sorted(set(imports.split())),
                                 "names": found.splitlines()}
            plan.names = {m: v for m, v in plan.names.items() if m in plan.name_keys}
            self.store.put("names", "names", json.dumps(plan.names).encode())
        # The keys as they are now that the modules are read.  A part is right for its key if the exporter had
        # imported every module in which the key says that something of the section is declared.
        case_keys = dict(plan.keys)
        plan.refresh()
        imported = None if whole else plan.all_imports(modules)

        def right(needed: set[str]) -> bool:
            return imported is None or needed <= imported

        for part, file in files.items():
            if part.startswith(("rules/", "status/")) and right(plan.found_in[part.split("/", 1)[1]]):
                self.store.put(part, plan.keys[part], file.read_bytes())
            elif not full and part.startswith(("cases/", "extras")):
                self.store.put(part, case_keys[part], file.read_bytes())
        if "base" in by_kind and right(plan.head_modules):
            tree = {str(p.relative_to(self.new / "base")): p.read_text(encoding="utf-8")
                    for p in sorted((self.new / "base").rglob("*")) if p.is_file()}
            # The environment lists heads in a different order under partial and full imports.
            separator = export_parts.RECORD.decode()
            tree["symbols"] = separator.join(sorted(tree["symbols"].split(separator)))
            self.store.put("base", plan.keys["base"], json.dumps(tree).encode())
        # The exporter reads and checks the tables at every request.
        self.store.put("tables", plan.keys["tables"], b"")
        if full:
            plan.cases()
            if (self.new / "engine").read_text().split() != plan.engine_ids:
                raise SystemExit("export: the conformance cases were rewritten with other rules than the parts have")
            for part, file in files.items():
                if part.startswith(("cases/", "extras")):
                    self.store.put(part, plan.keys[part], file.read_bytes())
        self.store.save()
        shutil.rmtree(self.new, ignore_errors=True)
        return True

    def update(self, full: bool) -> bool:
        """Bring every part up to date.  What the modules import and declare is known for sure only after the exporter
        read them, so the keys are computed again after each run; a part that is not right for its key is written
        again."""
        plan = self.plan
        for _ in range(6):
            stale, names = plan.stale(), plan.stale_names
            if not stale and not names:
                if not (stale := plan.cases()):
                    return True
            if not self.write(stale, names, full=full):
                return False
            full = False
        print("export: the parts are still out of date after six runs", file=sys.stderr)
        return False


def compare(plan: Plan, out: Path, digest: str) -> bool:
    """Write every part anew, and compare the parts and the files with those of the export in `out`."""
    path = export_parts.STORE.with_name("export-parts-compare")
    shutil.rmtree(path, ignore_errors=True)
    fresh = Plan(export_parts.Store(path, True))
    if not Exporter(fresh, False).update(True):
        return False
    export_parts.assemble(fresh, path / "files", digest)
    plan.check_unchanged()
    wrong = [f"the part {name}" for name in sorted({*plan.keys, *fresh.keys} - {"names"})
             if plan.store.index.get(name, [])[1:] != fresh.store.index.get(name, [])[1:]]
    if plan.names != fresh.names:
        wrong.append("the part names")
    for file in sorted(p for p in (path / "files").rglob("*") if p.is_file()):
        name = file.relative_to(path / "files")
        if not (out / name).is_file() or (out / name).read_bytes() != file.read_bytes():
            wrong.append(f"the file {name}")
    if wrong:
        print(f"export: ERROR: {len(wrong)} parts or files differ from those of a full export, so a part was reused "
              f"wrongly; the full export is in {path}:\n  " + "\n  ".join(wrong[:50]), file=sys.stderr)
        (plan.store.path / "index.json").unlink(missing_ok=True)
        return False
    print(f"export: compared {len(fresh.keys)} parts and all files with a full export: the same")
    shutil.rmtree(path, ignore_errors=True)
    return True


def main(argv: list[str]) -> int:
    options = ("--built", "--full", "--interpreted", "--compare")
    rest = [a for a in argv if a not in options]
    interpreted = "--interpreted" in argv
    full = "--full" in argv or interpreted
    if len(rest) > 1 or any(a.startswith("-") for a in rest) or ("--compare" in argv and full):
        print(__doc__, file=sys.stderr)
        return 2
    out = ROOT / (rest[0] if rest else "generated")
    start = time.monotonic()
    if aggregate.main(["--check"]):
        print("generated module lists are out of date: run just build", file=sys.stderr)
        return 1
    digest = os.environ.get("OSR_SOURCE_DIGEST") or subprocess.run(
        ["bash", str(ROOT / "scripts" / "source-digest.sh")], check=True, capture_output=True,
        text=True).stdout.strip()
    env = {**os.environ, "LAKE_RESTORE_ARTIFACTS": "true"}
    targets = ["OSRExport"] if interpreted else ["OSRExport", "OSRText:shared"]
    build = ["lake", "build", *targets]
    if "--built" not in argv and subprocess.run(build, cwd=ROOT, env=env).returncode != 0:
        print("could not build the OSRExport library", file=sys.stderr)
        return 1
    if not restore():
        print("could not build the OSR library", file=sys.stderr)
        return 1
    if "--built" in argv and subprocess.run(
            [*build, "--no-build", "--log-level=error"], cwd=ROOT, env=env).returncode != 0:
        recovery = " ".join(build)
        if (ROOT / ".lake/build/loial/log.jsonl").is_file():
            recovery = "LAKE_ARTIFACT_CACHE=false " + recovery
        print(f"export: --built requires up-to-date exporter files in .lake/build. "
              f"Run `{recovery}` from the repository root, then retry.", file=sys.stderr)
        return 1
    ready = time.monotonic()
    # The interpreted export is a check of the compiled one: it neither uses nor replaces its parts.
    store = export_parts.Store(export_parts.STORE.with_name("export-parts-interpreted") if interpreted
                               else export_parts.STORE, full)
    plan = Plan(store)
    planned = time.monotonic()
    # Without any stored part every part is written, so also the conformance cases in the same run.
    if not Exporter(plan, interpreted).update(full or not store.index):
        return 1
    written = time.monotonic()
    n, records = export_parts.assemble(plan, out, digest)
    store.prune(set(plan.keys))
    print(f"exported {n} integration rules and {records} fractional-power records to {rest[0] if rest else out.name}")
    print(f"export: start {ready - start:.1f} s, keys {planned - ready:.1f} s, parts {written - planned:.1f} s, "
          f"files {time.monotonic() - written:.1f} s", flush=True)
    if "--compare" in argv and not compare(plan, out, digest):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
