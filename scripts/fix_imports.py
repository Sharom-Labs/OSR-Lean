#!/usr/bin/env python3
"""Write the import list of Lean files (`just fix-imports [FILES]`).

    python3 scripts/fix_imports.py [FILES]             the files, or those that changed since sharom/main
    python3 scripts/fix_imports.py --check [FILES]     only say which headers are not what this script writes
    python3 scripts/fix_imports.py --no-check [FILES]  if imports only go, leave step 4 to the next build
    python3 scripts/fix_imports.py --draft FILE        give a draft a header with everything in it
    python3 scripts/fix_imports.py --all [--write]     every module of the library at once (see below)

For each file:

1. Lean compiles the file with the header it has.  If that fails, because the file is a draft with
   imports missing, Lean compiles it with the whole library in view.
2. scripts/imports/Facts.lean reads from the compiled file what it uses of other modules: declarations,
   syntax, tactics, simp lemmas, names in the text, and names in macros.  This takes about a second.
3. scripts/imports/graph.py picks the fewest imports that bring these modules.  An import is `public` only
   if a statement or an exposed definition needs it; one that only proofs need is a plain `import`.  More
   than five modules of Mathlib become the one import OSR.Toolkit.MathlibImports.
4. Lean compiles the file with exactly the new header.  If that fails, the old text is put back.

If other modules get something they use through an import of the file, that import stays.  An import that
the script cannot see the need for stays if its line ends with the comment `-- shake: keep`, and a file
that begins with `module -- shake: keep-all` is left alone (`lake shake` reads the same comments).

`--all` works from the compiled library and compiles nothing.  It computes all headers together, so no
import has to stay for the sake of another file, and says how much less a change would rebuild.  With
`--write` it writes them.  Every module is rebuilt after that.
"""
from __future__ import annotations

import argparse
import difflib
import functools
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from collections import defaultdict
from pathlib import Path
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import builder
import check_file
import check_mine
from check_file import BUILD, ROOT, lean_path
from imports import graph as g
from imports.graph import Import

WORK = ROOT / ".lake" / "fix-imports"
FACTS = ROOT / "scripts" / "imports" / "Facts.lean"
DRAFT = "OSRDraft"  # compiled by `everything`: it imports all that a draft may use
STATED = re.compile(r"OSR/Rubi/Chapter\d+/Section\w+/Stated\w*\.lean")  # scripts/state_rubi_rules.py writes their headers
MATHLIB = Import("Mathlib", True)
MANY = 100  # files that `--check` reads for the sake of one header; each takes some hundredths of a second
# What a draft does not see at first: proofs (a name from them is looked up), records, and tests.
HIDDEN = re.compile(r"OSR\.Rubi\..*\.Proofs\w*|OSR|OSR\.ThirdParty\..*")


class Refused(Exception):
    """Why a header can't be written; the file keeps its text."""


class Compiled(NamedTuple):
    """The files that Lean writes for a module."""
    olean: Path
    ilean: Path
    elsewhere: bool = False  # not on LEAN_PATH

    def request(self, module: str) -> list:
        o, ir = str(self.olean), self.olean.with_suffix(".ir")
        return [module, [str(self.ilean), [[o, o + ".server", o + ".private"], [f"{ir}.sig", str(ir)]] if self.elsewhere else []]]


def built(module: str) -> Compiled:
    base = BUILD / Path(*module.split("."))
    return Compiled(base.with_suffix(".olean"), base.with_suffix(".ilean"))


def lean_env() -> dict[str, str]:
    path = lean_path()
    if path is None:
        raise SystemExit("fix-imports: Mathlib or OSR is not built (CONTRIBUTING.md, \"Start in ten minutes\")")
    return {**os.environ, "LEAN_PATH": path}


# ------------------------------------------------------------------------------------------------ facts

class Facts(NamedTuple):
    graph: g.Graph
    uses: dict[str, g.Uses]
    providers: dict[str, set[str]]
    empty: set[str]  # modules that declare nothing: lists of imports


@functools.cache
def reader() -> tuple[list[str], str]:
    """How to start scripts/imports/Facts.lean, and the folder with Lean's own compiled files.  The script is
    compiled once per version, because it reads all of Mathlib's files: interpreted, that takes long."""
    libdir = subprocess.run(["lean", "--print-libdir"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
    version = hashlib.sha256(FACTS.read_bytes() + (ROOT / "lean-toolchain").read_bytes()).hexdigest()[:16]
    program = WORK / f"facts-{version}"
    if not program.exists():
        print("fix-imports: compiling scripts/imports/Facts.lean, once", flush=True)
        for old in WORK.glob("facts-*"):
            old.unlink()
        new = WORK / f"facts-{version}.{os.getpid()}"
        for command in ([*launcher(), "lean", f"--root={FACTS.parent}", "-c", f"{new}.c", str(FACTS)],
                        ["leanc", "-O2", "-o", str(new), f"{new}.c"]):
            if subprocess.run(command, cwd=ROOT, stdout=subprocess.DEVNULL).returncode != 0:
                return ["lean", "--run", str(FACTS)], libdir
        Path(f"{new}.c").unlink()
        new.replace(program)
    return [str(program)], libdir


def ask(request: dict) -> list[dict]:
    """The answer of scripts/imports/Facts.lean."""
    WORK.mkdir(parents=True, exist_ok=True)
    start, libdir = reader()
    path = WORK / f"request-{os.getpid()}.json"
    path.write_text(json.dumps({"modules": [], "load": [], "namespaces": [], "near": [], **request,
                                "path": [*lean_env()["LEAN_PATH"].split(":"), libdir]}))
    out = subprocess.run([*start, str(path)], cwd=ROOT, capture_output=True, text=True)
    path.unlink()
    if out.returncode != 0:
        raise Refused("scripts/imports/Facts.lean failed: " + (out.stderr or out.stdout).strip()[-1500:])
    return [json.loads(line) for line in out.stdout.splitlines()]


class Remembered:
    """What the compiled files of the library use, kept in .lake/fix-imports/uses.json until a file changes."""

    def __init__(self) -> None:
        self.path, self.version = WORK / "uses.json", check_file.stamp(FACTS)
        try:
            data = json.loads(self.path.read_text())
        except (OSError, ValueError):
            data = {}
        good = data.get("version") == self.version
        self.names: list[str] = data["names"] if good else []
        self.modules: dict[str, list] = data["modules"] if good else {}
        self.number = {n: k for k, n in enumerate(self.names)}

    def get(self, module: str, files: Compiled) -> tuple[set[tuple[str, str]], set[str], int] | None:
        found = None if files.elsewhere else self.modules.get(module)
        if not found or found[0] != check_file.stamp(files.olean):
            return None
        kinds = (*g.KINDS, g.ANY)
        return ({(self.names[n // 8], kinds[n % 8]) for n in found[1]}, {self.names[n] for n in found[2]}, found[3])

    def put(self, module: str, files: Compiled, needs, indirect, declares: int) -> None:
        def number(n: str) -> int:
            if n not in self.number:
                self.number[n] = len(self.names)
                self.names.append(n)
            return self.number[n]
        kinds = (*g.KINDS, g.ANY)
        self.modules[module] = [check_file.stamp(files.olean), [number(m) * 8 + kinds.index(k) for m, k in sorted(needs)],
                                [number(m) for m in sorted(indirect)], declares]

    def save(self) -> None:
        new = self.path.with_suffix(f".{os.getpid()}")
        new.write_text(json.dumps({"version": self.version, "names": self.names, "modules": self.modules}))
        new.replace(self.path)


def facts(modules: dict[str, Compiled], texts: dict[str, str], load: list[str] = ()) -> Facts:
    """What the modules use, and the graph of them, of `load`, and of all that they import."""
    opens = {m: g.opened(texts[m]) for m in modules}
    memory = Remembered()
    known = {m: found for m, c in modules.items() if (found := memory.get(m, c))}
    answer = ask({"modules": [c.request(m) for m, c in modules.items() if m not in known], "load": [*load, *known],
                  "namespaces": sorted({n for o in opens.values() for names in o for n in names})})
    listed, providers = [], defaultdict(set)
    for r in answer:
        if "module" in r:
            listed.append((r["module"], [Import(m, pub, meta, everything) for m, pub, meta, everything in r["imports"]]))
        elif "namespacesOf" in r:
            for n in r["found"]:
                providers[n].add(r["namespacesOf"])
        else:
            m = r["needsOf"]
            words = set(re.findall(r"[\w'?!]+", g.COMMENT.sub("", texts[m])))
            known[m] = ({(x, kind) for x, kind, _, _ in r["needs"]} | {(x, kind) for x, kind, w in r["doubtful"] if words & set(w)} | {(x, g.ANY) for x, _ in r["mentions"]},
                        {x for x, _ in r["indirect"] if g.ours(x)}, r["declares"])
            if not modules[m].elsewhere:
                memory.put(m, modules[m], *known[m])
    if any("needsOf" in r and not modules[r["needsOf"]].elsewhere for r in answer):
        memory.save()
    return Facts(g.Graph(listed), {m: g.Uses(frozenset(needs), frozenset(indirect), opens[m])
                                   for m, (needs, indirect, _) in known.items()},
                 providers, {m for m, (_, _, declares) in known.items() if not declares})


# ---------------------------------------------------------------------------------------------- library

@functools.cache
def sources() -> dict[str, Path]:
    return {m: p for m, p in check_file.sources().items() if "." in m and not m.startswith(("OSR.Generated.", "OSRTest.Generated."))}


@functools.cache
def source_imports() -> dict[str, list[str]]:
    return {m: check_file.imports_of(p) for m, p in sources().items()}


def dependents(module: str) -> set[str]:
    return check_mine.dependents(source_imports(), module)


def module_of(file: Path) -> str:
    """The module of a file of the library, or a name for a scratch file."""
    rel = file.relative_to(ROOT) if file.is_relative_to(ROOT) else None
    if rel and rel.parts[0] in ("OSR", "OSRTest"):
        return ".".join(rel.with_suffix("").parts)
    return "Scratch." + re.sub(r"\W", "_", file.stem)


def visible(module: str) -> list[str]:
    """The modules that a draft of `module` may use: compiled, and not importing it."""
    away = dependents(module) | {module}
    return sorted(m for m in sources() if m not in away and not HIDDEN.fullmatch(m) and not check_mine.RECORDS.fullmatch(m)
                  and m.startswith("OSR.") and built(m).olean.exists())


def everything(module: str) -> list[Import]:
    """All that is `visible`, through one compiled list if that is possible.  Of Mathlib, this has what the
    library uses: with all of it in view, instances come from unexpected places, which the file would
    then have to import."""
    mods = visible(module)
    if set(mods) != set(visible("")):
        return [Import(m, True) for m in mods]
    text = "module\n\n" + "".join(f"public import {m}\n" for m in mods)
    source, target = WORK / f"{DRAFT}.lean", BUILD / f"{DRAFT}.olean"
    if not (target.exists() and source.exists() and source.read_text() == text):
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text(text)
        done = lean(DRAFT, source, target)
        if done.errors:
            target.unlink(missing_ok=True)
            raise Refused("the library as a whole does not load:\n" + done.shown())
    return [Import(DRAFT, True)]


# --------------------------------------------------------------------------------------------- compiling

class Done(NamedTuple):
    errors: list[tuple[int, str]]  # (line, text)
    files: Compiled

    def shown(self, limit: int = 5) -> str:
        more = f"\n  and {len(self.errors) - limit} more errors" if len(self.errors) > limit else ""
        return "\n".join(f"  line {n}: {text}" for n, text in self.errors[:limit]) + more


def launcher() -> list[str]:
    """Wait until the machine has room for one more Lean process, if `one-lean` is there to say so.  Like
    `just check-file`, this checks single files, so it takes none of the slots for builds."""
    return [found, "--admit-only"] if (found := shutil.which("one-lean")) else []


def lean(module: str, source: Path, olean: Path) -> Done:
    """Compile one file as Lake does: with its module name and options, by its header."""
    setup = olean.with_suffix(".setup.json")
    olean.parent.mkdir(parents=True, exist_ok=True)
    setup.write_text(json.dumps({"name": module, "isModule": True, "importArts": {}, "dynlibs": [], "plugins": [],
                                 "options": {}}))
    for old in olean.parent.glob(f"{olean.stem}.*lean*"):
        if old != source:
            old.unlink()
    out = subprocess.run([*launcher(), "lean", "--json", *check_file.options(), "-Dlinter.unusedSimpArgs=false",
                          f"--setup={setup}", "-o", str(olean), "-i", str(olean.with_suffix(".ilean")),
                          "-c", str(olean.with_suffix(".c")), str(source)],
                         cwd=ROOT, env=lean_env(), stdout=subprocess.PIPE, text=True)  # one-lean says on stderr why it waits
    errors = []
    for line in out.stdout.splitlines():
        if line.startswith("{") and (m := json.loads(line)).get("severity") == "error":
            errors.append((m["pos"]["line"], m["data"]))
    if out.returncode != 0 and not errors:
        errors.append((0, out.stdout.strip()[-1500:] or f"lean stopped with exit code {out.returncode}"))
    return Done(errors, Compiled(olean, olean.with_suffix(".ilean"), True))


def compile_text(module: str, text: str, place: str) -> Done:
    base = WORK / place / Path(*module.split("."))
    base.parent.mkdir(parents=True, exist_ok=True)
    source = base.with_suffix(".source.lean")
    source.write_text(text, encoding="utf-8")
    return lean(module, source, base.with_suffix(".olean"))


def stamps() -> dict[str, list[int]]:
    """The sources that Lake found up to date, as `just check-file` remembers them."""
    try:
        return json.loads(check_file.STAMPS.read_text())
    except (OSError, ValueError):
        return {}


def build(modules: list[str], why: str) -> None:
    """Build modules (scripts/builder.py)."""
    print(f"fix-imports: {why}", flush=True)
    done = builder.build(modules, capture_output=True)
    if done.returncode != 0:
        raise Refused(f"{', '.join(modules)} must build first:\n" + (done.stdout + done.stderr).strip()[-1500:])
    mods = check_file.sources()
    up = set(modules).union(*(check_file.closure(mods[m], mods) for m in modules))
    check_file.STAMPS.write_text(json.dumps(stamps() | {str(mods[m]): check_file.stamp(mods[m]) for m in up}))


def build_imports(file: Path) -> None:
    """Build the modules that `file` imports if they are not compiled or older than their sources."""
    mods = check_file.sources()
    if old := check_file.stale(check_file.closure(file, mods), mods, stamps()):
        build([i for i in check_file.imports_of(file) if i in mods], f"{len(old)} imported modules may be out of date")


def up_to_date(module: str) -> bool:
    """Whether the library's compiled file of `module` belongs to its source, as `just check-file` decides."""
    mods = check_file.sources()
    return module in mods and not check_file.stale([module], mods, stamps())


# ------------------------------------------------------------------------------------------------ drafts

UNKNOWN = re.compile(r"[Uu]nknown (?:identifier|constant|namespace|attribute|tactic|option|declaration)[^`'\n]{0,20}[`']([^`'\s]+)[`']")
AMBIGUOUS = re.compile(r"[Aa]mbiguous")


@functools.cache
def declared() -> dict[str, str]:
    """Each declaration of the library -> its module, from the sources."""
    return {name: m for m, p in sources().items() if m.startswith("OSR.")
            for name in check_mine.declarations(p.read_text(encoding="utf-8"))}


def homes(name: str) -> dict[str, str]:
    """The declarations of the library that `name` can mean, with their modules."""
    return {full: m for full, m in declared().items() if full == name or full.endswith("." + name)}


def nearest(name: str, load: list[str]) -> list[str]:
    """Names like `name` in the library and Mathlib, with their modules."""
    last = name.rpartition(".")[2]
    found = {r["near"]: r["from"] for r in ask({"load": load, "near": [last[:4]]}) if "near" in r}
    found.update({n: m for n, m in declared().items() if n.rpartition(".")[2].startswith(last[:4])})
    by_last = defaultdict(list)
    for n in found:
        by_last[n.rpartition(".")[2]].append(n)
    close = difflib.get_close_matches(last, by_last, n=3, cutoff=0.75)
    return [f"{n} ({found[n]})" for c in close for n in sorted(by_last[c], key=len)[:2]]


def explain(module: str, done: Done, load: list[str]) -> str:
    """Why a draft does not compile although the whole library is in view."""
    away, out, seen = dependents(module), [], set()
    if twice := sorted({(n, line) for line, e in done.errors for n in re.findall(r"`([^`]+)` has already been declared", e)}):
        return "it declares names that the library has already:\n" + "\n".join(
            f"  line {line}: {n}" + (f" ({declared()[n]})" if n in declared() else "") for n, line in twice[:8])
    for line, text in done.errors:
        names = UNKNOWN.findall(text)
        if AMBIGUOUS.search(text):
            candidates = {n: declared()[n] for n in re.findall(r"[\w.'?!₀-₉]+", text) if n in declared()}
            out.append(f"  line {line}: {' '.join(text.split())[:300]}.  Write the full name"
                       + (": " + ", ".join(f"{n} ({m})" for n, m in sorted(candidates.items())) if candidates else "") + ".")
        for n in names:
            if n in seen:
                continue
            seen.add(n)
            if cycle := {full: m for full, m in homes(n).items() if m in away}:
                full, m = min(cycle.items())
                out.append(f"  line {line}: {full} is declared in {m}, which imports this file: that would be a cycle.")
            else:
                near = nearest(n, load)
                out.append(f"  line {line}: nothing is named {n}."
                           + (f"  Did you mean {', or '.join(near)}?" if near else ""))
    if out:
        return "it names something that the library doesn't have, or that is not clear:\n" + "\n".join(out[:8])
    return "it does not compile, even with the whole library in view:\n" + done.shown()


def compile_draft(module: str, body: g.Header, text: str) -> Done:
    """Compile a file with everything imported that it may use."""
    have = everything(module)
    blank = "\n" * (text.count("\n") - body.after.count("\n"))
    for _ in range(4):
        # one line of imports, and blank lines, so that errors have the line numbers of the file
        text = "module " + " ".join(map(str, have)) + " " + blank + body.after
        done = compile_text(module, text, "draft")
        if not done.errors:
            return done
        # a name that only a proofs module has is worth an import if it is clear which one
        found = {m for _, e in done.errors for name in UNKNOWN.findall(e) for m in homes(name).values()}
        found = {m for m in found - dependents(module) - {module} if not check_mine.RECORDS.fullmatch(m)}
        old = sorted(m for m in found if not up_to_date(m))
        if old:
            build(old, f"it uses {', '.join(old)}; Lake builds that first")
        more = [Import(m, True) for m in sorted(found - {i.module for i in have})]
        if not more and not old and any(UNKNOWN.search(e) for _, e in done.errors) and MATHLIB not in have:
            more = [MATHLIB]
        if not more and not old:
            break
        have += more
    raise Refused(explain(module, done, [i.module for i in have]))


# ---------------------------------------------------------------------------------------------- the header

class Plan(NamedTuple):
    imports: list[Import]
    relying: set[str]  # modules that get something through an import that stays for them


def survey(files: dict[str, Compiled], texts: dict[str, str], more: list[Import] = ()) -> Facts:
    """The facts about these modules and about all that depend on them."""
    asked = list(files)
    others = {m for x in files for m in dependents(x) if built(m).olean.exists()} - files.keys()
    texts = texts | {m: sources()[m].read_text(encoding="utf-8") for m in others}
    load = [i.module for i in more if i.module not in (DRAFT, MATHLIB.module) and (not g.ours(i.module) or built(i.module).olean.exists())]
    files = files | {m: built(m) for m in sorted(others)}
    f = facts(files, texts, [g.UMBRELLA, *load])
    if any(chooses(m, texts[m], f) for m in asked):
        # which module is the smallest must not depend on what else happens to be loaded
        f = facts(files, texts, [g.UMBRELLA, *load, *(m for m in sources() if m not in files and built(m).olean.exists())])
    return f


def chooses(module: str, text: str, f: Facts) -> bool:
    """Whether the file gets an import only because it opens a namespace: one of several could do."""
    chosen: set[str] = set()
    if module not in f.empty:
        g.wanted(f.graph, module, f.uses[module], [i for i in g.parse(text).imports if i.module in f.graph.index], f.providers, chosen)
    return bool(chosen)


def plan(module: str, old: list[Import], f: Facts) -> Plan:
    """The header of a compiled file.  `old`: its imports before; what others get through them stays."""
    old = [i for i in old if i.module in f.graph.index and i.module != DRAFT]
    if module in f.empty:  # a list of imports
        return Plan(sorted(old, key=g.order), set())
    new = g.wanted(f.graph, module, f.uses[module], old, f.providers)
    return Plan(*g.passed_on(f.graph, module, old, new, f.uses, f.providers))


KEEP = "-- shake: keep (Lean needs it here; no declaration says why)"


def rescues(old: list[Import], new: list[Import]) -> list[tuple[str, list[Import]]]:
    """Headers to try if Lean rejects `new`, from the least change on."""
    have = {i.module for i in new}
    out = []
    if g.UMBRELLA not in have:
        out.append(("with all of the Mathlib that proofs use", [*new, Import(g.UMBRELLA, keep=KEEP)]))
    if any(not i.public for i in new):
        out.append(("with public imports", [i if i.public else i._replace(public=True, keep=KEEP) for i in new]))
    for i in sorted(old, key=lambda i: (not g.ours(i.module), i)):
        if i.module not in have and i.module not in (DRAFT, g.UMBRELLA):
            out.append((f"with {i.module}", [*new, i._replace(public=False, keep=KEEP)]))
    return out


class Result(NamedTuple):
    before: int
    imports: list[Import]
    text: str
    notes: list[str]


def fix(module: str, file: Path, trust: bool = False) -> Result:
    """The text of `file` with the right header.  Lean has compiled it, or, with `trust`, it had compiled the
    file before and the header only got shorter."""
    text = file.read_text(encoding="utf-8")
    h, notes = g.parse(text), []
    if h.keep_all:
        return Result(len(h.imports), list(h.imports), text, ["left alone (shake: keep-all)"])
    if h.imports and not h.is_module:
        raise Refused("it has imports but does not begin with `module`; the library's files do")
    old = [i for i in h.imports if i.module not in (DRAFT, MATHLIB.module)]
    done = None
    if up_to_date(module):
        done = Done([], built(module))
    elif old and len(old) == len(h.imports) and all(not g.ours(i.module) or i.module in sources() for i in old):
        build_imports(file)
        done = compile_text(module, text, "now")
    good = done is not None and not done.errors
    if not good:
        done = compile_draft(module, h, text)
    new = plan(module, old, survey({module: done.files}, {module: text}, old))
    tried = set()
    for _ in range(6):
        out = g.render(h, new.imports)
        if out == text and good:
            break
        if trust and good and not {i.module for i in new.imports} - {i.module for i in old}:
            notes.append("not compiled with the new header; your next build does that")
            break
        tried.add(out)
        done = compile_text(module, out, "new")
        if done.errors:
            first = done
            for how, imports in rescues(list(h.imports) if good else [], new.imports)[:8]:
                out = g.render(h, imports)
                done = compile_text(module, out, "new")
                if not done.errors:
                    notes.append(f"compiles only {how}")
                    new = new._replace(imports=sorted(imports, key=g.order))
                    break
            else:
                raise Refused("Lean rejects the file with the imports that it seems to need ("
                              + ", ".join(i.module for i in new.imports) + "):\n" + first.shown())
        again = plan(module, new.imports, survey({module: done.files}, {module: out}))
        if g.render(h, again.imports) == out:
            break
        if g.render(h, again.imports) in tried:  # keep what compiles
            break
        new = again._replace(relying=again.relying | new.relying)
    if new.relying:
        notes.append(f"{len(new.relying)} other files get something through an import that stays")
    if module.startswith(("OSR.Toolkit.", "OSR.Heads.")) or ".Lemmas" in module:
        if rules := [i.module for i in new.imports if g.RULE_MODULE.match(i.module)]:
            notes.append("shared, but it uses the rules of " + ", ".join(rules))
    return Result(len(h.imports), new.imports, out, notes)


def check(files: list[Path]) -> list[Path]:
    """The files whose header is not what `fix` would write, from the compiled files.  Nothing is compiled."""
    todo = {}
    for file in files:
        text = file.read_text(encoding="utf-8")
        h = g.parse(text)
        if h.is_module and not h.keep_all and built(module_of(file)).olean.exists():
            memory = Remembered()
            new = sum(built(m).olean.exists() and not memory.get(m, built(m)) for m in dependents(module_of(file)))
            if new > MANY:
                print(f"{shown(file)}: not checked, because {new} files that depend on it have to be read first; "
                      "just fix-imports does that")
                continue
            todo[module_of(file)] = (file, h, text)
    if not todo:
        return []
    f = survey({m: built(m) for m in todo}, {m: text for m, (_, _, text) in todo.items()})
    return [file for m, (file, h, text) in todo.items() if plan(m, list(h.imports), f).imports != list(h.imports)]


def changed(base: str = "sharom/main") -> list[Path]:
    """The changed files whose header an author writes."""
    from verify_changed import changed_files, resolve_base
    return [ROOT / f for f in changed_files(resolve_base(base, explicit=False))
            if check_mine.is_source(f) and (ROOT / f).exists() and not STATED.fullmatch(f)]


def in_order(files: list[Path]) -> list[Path]:
    """The files, each after those that it imports."""
    mods = {module_of(f): f for f in files}
    out: list[Path] = []

    def visit(m: str) -> None:
        if (f := mods.pop(m, None)) is not None:
            for i in check_file.imports_of(f):
                visit(i)
            out.append(f)
    for m in sorted(mods):
        visit(m)
    return out


# ------------------------------------------------------------------------------------------ whole library

def reach(graph: g.Graph) -> int:
    """How much a change rebuilds, summed over the shared modules: for each, the number of proofs modules
    that Lake checks again if its public part changes."""
    shared = sum(1 << n for n, m in enumerate(graph.names) if m.startswith("OSR.") and ".Proofs" not in m
                 and ".Stated" not in m and not check_mine.RECORDS.fullmatch(m))
    return sum((graph.everything(graph.reach[n]) & shared).bit_count() for n, m in enumerate(graph.names)
               if re.fullmatch(r"OSR\.Rubi\..*\.Proofs\w*", m))


def whole_library(write: bool) -> int:
    """All headers, computed together from the compiled files."""
    texts = {m: p.read_text(encoding="utf-8") for m, p in sources().items() if built(m).olean.exists()}
    headers = {m: h for m, t in texts.items() if (h := g.parse(t)).is_module}
    f = facts({m: built(m) for m in headers}, texts, [g.UMBRELLA])
    graph, before = f.graph, reach(f.graph)
    lines = changed_count = 0
    todo = {}
    for n, m in enumerate(graph.names):
        if m in headers and m not in f.empty and not headers[m].keep_all:
            old = [i for i in headers[m].imports if i.module in graph.index]
            graph.imports[n] = new = g.wanted(graph, m, f.uses[m], old, f.providers)
            if g.render(headers[m], new) != texts[m]:
                changed_count += 1
                todo[m] = new
            lines += len(old) - len(new)
        if g.ours(m):
            graph.reach[n] = graph.through(graph.imports[n])
    print(f"{changed_count} of {len(headers)} headers change, with {lines} fewer import lines in all")
    print(f"summed reach (proofs modules that import a shared module, summed over the shared modules): {before:,} now, {reach(graph):,} after")
    if write:
        for m, new in todo.items():
            sources()[m].write_text(g.render(headers[m], new), encoding="utf-8")
        print("written; build the library now, and mark an import `-- shake: keep` where Lean needs it back")
    return 0


# ------------------------------------------------------------------------------------------- command line

def shown(file: Path) -> str:
    return str(file.relative_to(ROOT)) if file.is_relative_to(ROOT) else str(file)


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0], epilog="See the text at the top of this script.")
    ap.add_argument("files", nargs="*", type=Path, help="Lean files; without any, those that changed since sharom/main")
    ap.add_argument("--check", action="store_true", help="write nothing; exit 1 if a header would change")
    ap.add_argument("--draft", action="store_true", help="give the files a header with the whole library in it")
    ap.add_argument("--dry-run", action="store_true", help="do all the work, but don't write the files")
    ap.add_argument("--no-check", action="store_true",
                    help="if imports only go, leave the check of the new header to your next build")
    ap.add_argument("--all", action="store_true", help="compute all headers of the library at once")
    ap.add_argument("--write", action="store_true", help="with --all: write them")
    a = ap.parse_args(argv)
    if a.all:
        return whole_library(a.write)
    files = [f.resolve() for f in a.files] or changed()
    if missing := [f for f in files if not f.is_file()]:
        raise SystemExit(f"fix-imports: no such file: {missing[0]}")
    if not files:
        print("fix-imports: no changed Lean files")
        return 0
    if a.check:
        wrong = check(files)
        for f in wrong:
            print(f"{shown(f)}: run just fix-imports")
        return 1 if wrong else 0
    failed = []
    todo = in_order(files)
    while todo:
        waiting = []
        for f in todo:
            module, start = module_of(f), time.time()
            try:
                if a.draft:
                    h = g.parse(f.read_text(encoding="utf-8"))
                    f.write_text(g.render(h, [*everything(module), MATHLIB]), encoding="utf-8")
                    print(f"{shown(f)}: the whole library is in view; run just fix-imports when the proof is done")
                    continue
                r = fix(module, f, a.no_check)
            except Refused as e:
                waiting.append((f, e))
                continue
            old = f.read_text(encoding="utf-8")
            if r.text != old and not a.dry_run:
                f.write_text(r.text, encoding="utf-8")
                sources.cache_clear(), source_imports.cache_clear(), check_mine.namespaces.cache_clear()
            public = sum(i.public for i in r.imports)
            print(f"{shown(f)}: " + (f"right already, {len(r.imports)} imports" if r.text == old else
                                     f"{r.before} imports before, {len(r.imports)} now ({public} public)")
                  + f", {time.time() - start:.0f} s" + "".join(f"\n  {n}" for n in r.notes), flush=True)
        if len(waiting) == len(todo):  # none was fixed in this round: a file can wait for another one
            failed = waiting
            break
        todo = [f for f, _ in waiting]
    for f, e in failed:
        print(f"{shown(f)}: not changed: {e}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
