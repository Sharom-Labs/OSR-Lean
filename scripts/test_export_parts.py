#!/usr/bin/env python3
"""The export with reused parts is the full export, byte for byte (`just test-export`).

    python3 scripts/test_export_parts.py [--whole] [--keep]

Copies a few sections with everything they import, compiled files included, to a small project under
`.lake/export-test/`, changes it step by step, and after every step compares `scripts/export.py` with
`scripts/export.py --full`:

* nothing changed; one proof changed; one condition of a rule changed; one row of `data/rule-notes.tsv` changed; a
  theorem removed; the proof of a lemma changed that several sections use;
* and both must fail when a lemma's proof uses `sorry`, when a proof is in a module where discovery doesn't look for it,
  and when a note names no rule.

It also checks which parts were written again, and that `scripts/validate.py` finds the same errors with and without
`--full`.  The library must be built (`just build`); nothing outside the copy
is changed.  `--whole` takes the whole library, not a few sections (only the steps in the list's first point).  `--keep` leaves the copy there.
"""
from __future__ import annotations

import filecmp
import hashlib
import json
import os
import resource
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import aggregate  # noqa: E402
import export_parts  # noqa: E402

COPY = ROOT / ".lake" / "export-test"
SECTIONS = [
    "OSR.Rubi.Chapter01.Section01_01_02_05.StatedRule039",
    "OSR.Rubi.Chapter01.Section01_03_01Version4_16.StatedVersion4_16Rule001",  # v1 proofs over ℝ: the conformance cases are rewritten with these rules
    "OSR.Rubi.Chapter01.Section01_03_03.StatedRules022To023",  # no proofs module
    "OSR.Rubi.Chapter01.Section01_04_01.StatedRule011",
    "OSR.Rubi.Chapter03.Section03_02_03.StatedRule021",
    "OSR.Rubi.Chapter06.Section06_01_10.StatedRules001To002",
    "OSR.Rubi.Chapter07.Section07_02_06.ProofsRule024AndUnreleasedRule026OfLinearInArccoshOfFunctionByPartsPart2",  # branch cuts over ℝ, thin
]
CLONE = ["cp", "-cp"] if sys.platform == "darwin" else ["cp", "-p", "--reflink=auto"]
START = time.monotonic()


def say(text: str) -> None:
    print(f"[{time.monotonic() - START:5.1f} s] {text}", flush=True)


def cpu() -> float:
    """The processor time of all commands so far: on a busy machine the time on the clock says nothing."""
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def path_of(module: str) -> Path:
    return Path(*module.split("."))


def copy_files(files: list[Path]) -> None:
    """Copy files (relative to the root) with their times, which Lake's records are compared with."""
    by_dir: dict[Path, list[str]] = {}
    for f in files:
        by_dir.setdefault(f.parent, []).append(str(f))
    for d, names in by_dir.items():
        (COPY / d).mkdir(parents=True, exist_ok=True)
        for i in range(0, len(names), 500):
            subprocess.run([*CLONE, *names[i:i + 500], str(COPY / d)], cwd=ROOT, check=True)


def set_up(whole: bool) -> None:
    shutil.rmtree(COPY, ignore_errors=True)
    COPY.mkdir(parents=True)
    layout = export_parts.table_rows(ROOT / "data/layout-v2.tsv")
    header, rows = layout[0], [r for r in layout[1:] if whole or r[2] in SECTIONS]
    ids = {r[0] for r in rows}
    # The modules: what the sections and the exporter import.
    todo = [aggregate.module_name(p) for d in ("OSRExport", "OSRText") for p in sorted(Path(ROOT / d).glob("*.lean"))]
    todo += aggregate.osr_modules() if whole else [r[i] for r in rows for i in (2, 3)]
    # A subset of rules still exports the full registry, including heads those rules do not use.
    if not whole:
        todo += sorted(aggregate.module_name(p) for p in (ROOT / "OSR/Heads").rglob("*.lean"))
    modules: set[str] = set()
    while todo:
        m = todo.pop()
        source = ROOT / path_of(m).with_suffix(".lean")
        if m not in modules and m.split(".")[0] in ("OSR", "OSRExport", "OSRText", "OSRTest") and source.exists():
            modules.add(m)
            todo += export_parts.imports_of(source)
    here = [Path(f) for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "scripts/aggregate.py",
                              "scripts/export.py", "scripts/export_parts.py", "scripts/rule_names.py", "scripts/Export.lean",
                              "scripts/source-digest.sh", "scripts/validate.py", "schemas/ruleset.schema.json")]
    here += [Path(p.name) for p in sorted(ROOT.glob("OSR*.lean"))]
    copy_files(here + [path_of(m).with_suffix(".lean") for m in sorted(modules)])
    if whole:
        for part in ("lib", "ir"):
            (COPY / ".lake/build").mkdir(parents=True, exist_ok=True)
            subprocess.run([CLONE[0], "-R", *CLONE[1:], f".lake/build/{part}", str(COPY / ".lake/build")], cwd=ROOT,
                           check=True)
    else:
        names: dict[Path, set[str]] = {}
        for m in modules:
            for kind in ("lib/lean", "ir"):
                p = Path(".lake/build", kind, path_of(m))
                names.setdefault(p.parent, set()).add(p.name)
        copy_files([d / f for d, stems in names.items() if (ROOT / d).is_dir()
                    for f in os.listdir(ROOT / d) if f.split(".")[0] in stems and (ROOT / d / f).is_file()]
                   + [p.relative_to(ROOT) for p in (ROOT / ".lake/build/lib").glob("libOSR_OSRText*")])
    (COPY / ".lake/packages").symlink_to((ROOT / ".lake/packages").resolve())
    (COPY / "data").mkdir()

    def write(name: str, keep: list[list[str]]) -> None:
        (COPY / "data" / name).write_text("".join("\t".join(r) + "\n" for r in keep), encoding="utf-8")

    write("layout-v2.tsv", [header, *rows])
    write("rule-notes.tsv", [r for r in export_parts.table_rows(ROOT / "data/rule-notes.tsv")
                             if r[0].startswith("=") or r[0] in ids])
    for name in ("no-instance.tsv", "no-common-domain.tsv"):
        table = export_parts.table_rows(ROOT / "data" / name)
        write(name, table[:1] + [r for r in table[1:] if r[0] in ids])
    shutil.copy(ROOT / "data/not-migrated.tsv", COPY / "data")


def run(*command: str) -> subprocess.CompletedProcess:
    # The test's changes don't go into a shared cache of compiled files.
    env = {**os.environ, "LAKE_ARTIFACT_CACHE": "false"}
    return subprocess.run(command, cwd=COPY, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def must(r: subprocess.CompletedProcess, what: str) -> str:
    if r.returncode:
        sys.exit(f"FAILED: {what}\n{r.stdout[-4000:]}")
    return r.stdout


def build() -> None:
    must(run(sys.executable, "scripts/aggregate.py"), "aggregate.py")
    must(run("lake", "build", "--log-level=error", "OSR", "OSRExport"), "the build")


def check_stale_exporter() -> None:
    for file in ("OSRExport/StandardForm.lean", "OSRText/StandardForm.lean"):
        path = COPY / file
        source = path.read_bytes()
        # The compiled files still exist: a missing-file check would accept them.
        try:
            path.write_bytes(source + b"\n-- Change the source after the build.\n")
            result = export("stale-exporter")
            if (result.returncode != 1 or "lake build OSRExport OSRText:shared" not in result.stdout
                    or "StandardForm" not in result.stdout or (COPY / "stale-exporter").exists()):
                sys.exit(f"FAILED: --built used stale {file} or gave no recovery command\n{result.stdout}")
        finally:
            path.write_bytes(source)
    say("--built refuses stale OSRExport and OSRText before writing files")


def edit(file: str, old: str, new: str) -> None:
    p = COPY / file
    text = p.read_text(encoding="utf-8")
    if old not in text:
        sys.exit(f"FAILED: the test's text is not in {file}: {old}")
    p.unlink()  # the copy may share its data with the original
    p.write_text(text.replace(old, new, 1), encoding="utf-8")


def export(out: str, *options: str) -> subprocess.CompletedProcess:
    return run(sys.executable, "scripts/export.py", out, "--built", *options)


def differences(a: Path, b: Path) -> list[str]:
    files = {str(p.relative_to(d)) for d in (a, b) for p in d.rglob("*") if p.is_file()}
    return sorted(f for f in files
                  if not ((a / f).exists() and (b / f).exists() and filecmp.cmp(a / f, b / f, shallow=False)))


INDEX = COPY / ".lake/export-parts/index.json"


def stored() -> dict[str, list[str]]:
    index = json.loads(INDEX.read_text())
    return {k: v for k, v in index.items() if k not in ("names", "tables")}


def compare(what: str, expected: set[str] | None) -> None:
    """Export with reused parts, then in full, and compare.  `expected`: the parts written again."""
    before = stored()
    begin = cpu()
    log = must(export("reused"), f"{what}: the export with reused parts")
    middle = cpu()
    after = stored()
    written = {k for k in after if before.get(k) != after[k]}
    if expected is not None and written != expected:
        sys.exit(f"FAILED: {what}: written again: {sorted(written)}, expected {sorted(expected)}\n{log}")
    must(export("full", "--full"), f"{what}: the full export")
    end = cpu()
    if bad := differences(COPY / "reused", COPY / "full"):
        sys.exit(f"FAILED: {what}: the export with reused parts differs from the full one in {', '.join(bad)}")
    parts = ", ".join(sorted(written)) or "no part"
    say(f"{what}: the same (processor time: {middle - begin:.1f} s with reused parts, {end - middle:.1f} s in full; "
        f"written again: {parts if len(written) < 6 else f'{len(written)} parts'})")


def refuse(what: str, reason: str) -> None:
    """Both exports must fail, with `reason`."""
    for options in ([], ["--full"]):
        r = export("refused", *options)
        if r.returncode == 0 or reason not in r.stdout:
            sys.exit(f"FAILED: {what}: export.py {' '.join(options)} should fail with '{reason}'\n{r.stdout[-3000:]}")
    say(f"{what}: refused, with reused parts and in full")


def check_other_store() -> None:
    """With `OSR_EXPORT_STORE`, the usual store is neither used nor changed."""
    before = INDEX.read_bytes()
    os.environ["OSR_EXPORT_STORE"] = str(COPY / "store")
    log = must(export("other"), "an export with another store")
    must(run("uv", "run", "-q", "--script", "scripts/validate.py", "schemas/ruleset.schema.json",
             "other/integration.osr.json"), "validation with another store")
    del os.environ["OSR_EXPORT_STORE"]
    if f"writing {len(SECTIONS)} rules" not in log or INDEX.read_bytes() != before or differences(COPY / "reused", COPY / "other"):
        sys.exit(f"FAILED: the export with another store used or changed the usual one\n{log}")
    if not (COPY / "store/validated.json").exists():
        sys.exit("FAILED: validate.py doesn't use the other store")
    say("another store: a full export, and the usual store is as it was")


STALE = """
import sys
sys.path.insert(0, "scripts")
import export_parts
plan = export_parts.Plan(export_parts.Store(export_parts.STORE, False))
stale = set(plan.stale())
if not stale:
    stale |= set(plan.cases())
print(len(stale), len(set(plan.keys) - {"names"}))
"""


def check_everything_stale() -> None:
    """Another toolchain or manifest makes every part stale, whatever it was made from."""
    if must(run(sys.executable, "-c", STALE), "the plan").split()[0] != "0":
        sys.exit("FAILED: parts are stale although nothing changed")
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        file = COPY / name
        good = file.read_bytes()
        file.unlink()  # the copy may share its data with the original
        file.write_bytes(good + b"\n")
        stale, parts = must(run(sys.executable, "-c", STALE), "the plan").split()
        file.write_bytes(good)
        # The keys of the conformance cases are made only when the other parts are up to date.
        if stale != parts or int(parts) < 2 * len(SECTIONS) + 2:
            sys.exit(f"FAILED: after a change of {name}, {stale} of {parts} parts are stale")
    say("another toolchain, manifest, or lakefile: every part is stale")


def check_comparison() -> None:
    """`--compare` accepts the good parts, and finds a stored part that is wrong although its key and its hash fit."""
    # Recompute the base with only its imports; discovery order must not change the part.
    (INDEX.parent / "base").unlink()
    must(export("reused", "--compare"), "--compare after regenerating the base part")
    index = json.loads(INDEX.read_text())
    part = next(k for k in sorted(index) if k.startswith("cases/"))
    file = INDEX.parent / part
    wrong = file.read_bytes() + b" "
    file.write_bytes(wrong)
    index[part][1] = hashlib.sha256(wrong).hexdigest()
    INDEX.write_text(json.dumps(index))
    r = export("reused", "--compare")
    if r.returncode == 0 or f"the part {part}\n" not in r.stdout or INDEX.exists():
        sys.exit(f"FAILED: --compare doesn't refuse a wrong part {part}\n{r.stdout[-3000:]}")
    must(export("reused", "--compare"), "--compare after a wrong part")
    say("--compare finds a part that was reused wrongly, and the next export is right again")


def check_validation() -> None:
    """scripts/validate.py with and without what it knows about the sections: the same result, also for a bad file."""
    file = COPY / "reused/integration.osr.json"

    def validate(*options: str) -> tuple[int, str]:
        r = run("uv", "run", "-q", "--script", "scripts/validate.py", *options, "schemas/ruleset.schema.json", str(file))
        return r.returncode, "\n".join(line.split(" (")[0] for line in r.stdout.splitlines())

    good = file.read_text(encoding="utf-8")
    if validate("--full")[0] or validate()[0]:
        sys.exit("FAILED: the export is not valid")
    if "(0 rules checked" not in run("uv", "run", "-q", "--script", "scripts/validate.py", "schemas/ruleset.schema.json",
                                     str(file)).stdout:
        sys.exit("FAILED: validate.py checks sections again that it found valid")
    middle = good.index('"rules":\n [{') + (len(good) - good.index('"rules":\n [{')) // 2
    for what, bad in {
        "a wrong status": good[:middle] + good[middle:].replace('"status": "', '"status": "x', 1),
        "a missing member": good[:middle] + good[middle:].replace('"priority": ', '"priorities": ', 1),
        "a symbol that the table lacks": good.replace('"name": "int"', '"name": "int1"', 1),
        "no comma between two rules": good[:middle] + good[middle:].replace("},\n  {", "}\n  {", 1),
        "text after the end": good + "]",
    }.items():
        if bad == good:
            sys.exit(f"FAILED: the test can't make {what}")
        file.write_text(bad, encoding="utf-8")
        full, reused = validate("--full"), validate()
        if full != reused or full[0] != 1:
            sys.exit(f"FAILED: {what}: validate.py --full gives {full}, without it {reused}")
    file.write_text(good, encoding="utf-8")
    say("validation: the same result for the export and for five broken files, with and without --full")


def main(argv: list[str]) -> int:
    if set(argv) - {"--whole", "--keep"}:
        print(__doc__, file=sys.stderr)
        return 2
    whole = "--whole" in argv
    set_up(whole)
    say("copied " + ("the library" if whole else f"{len(SECTIONS)} sections"))
    build()
    say("built")
    check_stale_exporter()
    must(export("full", "--full"), "the first export")
    compare("nothing changed", set())
    check_everything_stale()
    check_other_store()
    check_comparison()
    check_validation()

    proofs = "OSR/Rubi/Chapter06/Section06_01_10/ProofsRules001To002OfLinearPowerInUnevaluated.lean"
    two = "rubi06_01_10Rule002LinearPowerTimesPowerOfLinearInCoshUnevaluated"
    six = "OSR.Rubi.Chapter06.Section06_01_10.StatedRules001To002"
    # It also imports a module of Mathlib that nothing else imports.
    edit(proofs, "reductionHoldsForAllExponents_self (by decide)", "id (reductionHoldsForAllExponents_self (by decide))")
    edit(proofs, "\npublic import ", "\npublic import Mathlib.Combinatorics.Pigeonhole\npublic import ")
    build()
    compare("a proof changed, and imports a module of Mathlib that nothing imported", {f"status/{six}"})

    four = "OSR.Rubi.Chapter01.Section01_04_01.StatedRule011"
    edit("OSR/Rubi/Chapter01/Section01_04_01/StatedRule011.lean", '[.ne (.var "c") (.int 0),', '[.ne (.var "c") (.int 0),\n    .ne (.var "c") (.int 5),')
    build()
    compare("a condition changed", {f"rules/{four}", f"status/{four}"})

    notes = COPY / "data/rule-notes.tsv"
    rule = "integration.rubi01_04_01Rule011XPowerTimesFunctionUnevaluated"
    rows = [r for r in export_parts.table_rows(notes) if r[0] != rule] + [[rule, "A note of the test."]]
    good = "".join("\t".join(r) + "\n" for r in rows)
    notes.write_text(good, encoding="utf-8")
    compare("a note changed", {f"status/{four}"})

    edit(proofs, f"theorem {two}_holds_complex : {two}.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|\n  reductionHoldsForAllExponents_self (by decide)\n", "")
    build()
    compare("a theorem removed", {f"status/{six}"})

    # `reductionHoldsForAllExponents_self` is used by the proofs of four of the sections, and imported by most.
    edit("OSR/Toolkit/SubstitutionRule.lean", "  · obtain rfl : i = (n, F) := by simpa using hi\n    exact hF\n",
         "  · obtain rfl : i = (n, F) := by simpa using hi\n    exact id hF\n")
    build()
    compare("a shared lemma's proof changed", None)
    if whole:
        return finish(argv)

    notes.write_text(good + "integration.no_such_rule\tA note.\n", encoding="utf-8")
    refuse("a note of no rule", "integration.no_such_rule")
    notes.write_text(good, encoding="utf-8")

    wrong = next(r[4] for r in export_parts.table_rows(COPY / "data/layout-v2.tsv")
                                      if r[2] == "OSR.Rubi.Chapter01.Section01_03_03.StatedRules022To023") + "_holds_real"
    moved = f"\ntheorem _root_.{wrong} : True := trivial\n\nend\n\nend OSR.Rubi"
    edit(proofs, "\nend\n\nend OSR.Rubi", moved)
    build()
    refuse("a proof in another section's module", f"{wrong} is declared in OSR.Rubi.Chapter06.Section06_01_10.ProofsRules001To002OfLinearPowerInUnevaluated")
    edit(proofs, moved, "\nend\n\nend OSR.Rubi")
    build()

    # A proof uses a lemma of one module, whose proof uses a lemma of another one.
    toolkit = COPY / "OSR/Toolkit"
    first = "module\n\npublic import OSR.HeadSemantics\n\npublic section\n\n{}theorem ExportTest.first : True := {}\n"
    (toolkit / "ExportTestFirst.lean").write_text(first.format("", "trivial"), encoding="utf-8")
    (toolkit / "ExportTestSecond.lean").write_text(
        "module\n\npublic import OSR.Toolkit.ExportTestFirst\n\npublic section\n\n"
        "theorem ExportTest.second : True := id ExportTest.first\n", encoding="utf-8")
    edit(proofs, "\npublic import ", "\npublic import OSR.Toolkit.ExportTestSecond\npublic import ")
    edit(proofs, "id (reductionHoldsForAllExponents_self (by decide))",
         "(fun _ : True => reductionHoldsForAllExponents_self (by decide)) ExportTest.second")
    build()
    compare("a proof uses two new lemmas", {f"status/{six}"})
    (toolkit / "ExportTestFirst.lean").write_text(
        first.format("private theorem ExportTest.unproved : True := by sorry\n\n", "ExportTest.unproved"), encoding="utf-8")
    build()
    refuse("a lemma behind a lemma uses sorry", "depends on forbidden axioms [sorryAx]")
    return finish(argv)


def finish(argv: list[str]) -> int:
    if "--keep" not in argv:
        shutil.rmtree(COPY)
    say("passed")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
