"""The parts of the export: which of them are up to date, and the files made of them (used by scripts/export.py).

The Integration set is exported section by section; a section is the rows of `data/layout-v2.tsv` with one stated
module.  The parts, kept under `.lake/export-parts/`:

| Part | What it has (written by `OSRExport/Request.lean`) |
|---|---|
| `rules/<section>` | formulas, conditions, identifiers, names |
| `status/<section>` | which proofs exist, over what, with which axioms, and the findings |
| `cases/<section>`, `extras` | the conformance cases of the section's rules, and those of no rule |
| `base` | the registry, the rule sets with a catalogue, the symbol table's entries, the files without rules |
| `tables` | nothing: that the tables in `data/` passed the checks of the whole tables |
| `names` | for every module, its imports and the declarations that discovery looks up by name |

**When a part is reused.**  `index.json` has for each part its *key*, a hash of everything it was made from, and the
hash of its content.  A part is used only if both match now; otherwise it is written again.  The keys use what
Lake wrote next to each compiled file: the hashes of its content (never its time).  A module whose compiled files
are newer than Lake's record, or have no record, is hashed here, and its parts are written again.

Every key has the exporter's code (sources, compiled code, and all modules it imports), the toolchain, and the
manifest.  "All it imports" ends at the modules of other packages: a module's key has the hashes in Lake's record of
those that it imports.  And:

* rules: the section's rows, the compiled files of the module that declares each rule, and of all it imports;
* status: the section's rows in all tables; the compiled files of the section's modules, and of every module that
  they import directly or indirectly; and in which module each name that discovery looks for is declared, in the
  whole library, so a proof that appears in, or moves to, another module is noticed;
* cases: the rules of the section, and every rule that the reference rewriter tries.

**The axioms of a theorem** depend on everything its proof uses, also in other modules.  Lean computes them when it
compiles a module, from the proofs there and the axioms recorded in the modules it imports, and writes them into the
module's public file (`.olean`); `collectAxioms` reads them there, in a full export as well.  So a proof that begins to
use `sorry` or a new axiom changes the public file of its module, and the key of a status part has the public file of
every imported module.  The private file (`.olean.private`: the proofs themselves) of a module that has lemmas only
(`lemmas_only`) is not in the keys of the sections that import it: a new proof of the same lemma with the same axioms
changes nothing that the export reads.  (The modules that the heads are defined with count with all their files, because
the exporter unfolds a head's definition.)
"""
from __future__ import annotations

import contextlib
import fcntl
import hashlib
import json
import os
import re
import shutil
from pathlib import Path

import aggregate
import rule_names
import rule_notes

ROOT = Path(__file__).resolve().parent.parent
BUILD = ROOT / ".lake" / "build" / "lib" / "lean"
# `OSR_EXPORT_STORE` names another folder.  With an empty one, nothing that was stored before is used: so are changes
# exported that may not leave anything for later exports.
STORE = Path(os.environ.get("OSR_EXPORT_STORE") or ROOT / ".lake" / "export-parts").resolve()

# Written in place of the source digest, of the same length.
DIGEST_MARK = "@@SOURCE_DIGEST@@".ljust(64, "_")
FIELD, RECORD = b"\x1f", b"\x1e"
TOOLCHAIN = ("Init", "Std", "Lean", "Lake")
CODE = ("scripts/export.py", "scripts/export_parts.py", "scripts/rule_names.py", "scripts/rule_notes.py",
        "scripts/Export.lean", "lean-toolchain",
        "lake-manifest.json", "lakefile.toml")
TABLES = ("data/rule-notes.tsv", "data/no-instance.tsv", "data/no-common-domain.tsv", "data/not-migrated.tsv",
          "data/variant-coverage-sources.tsv", "data/condition-ranges.tsv")

IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+?)\s*$")


def imports_of(path: Path) -> list[str]:
    """The modules a source file imports (its header: everything before the first command)."""
    out, comment = [], 0
    for line in path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if comment:
            comment += s.count("/-") - s.count("-/")
            continue
        if s.startswith("/-"):
            comment = s.count("/-") - s.count("-/")
            continue
        if not s or s.startswith("--") or s in ("module", "prelude"):
            continue
        m = IMPORT.match(s)
        if not m:
            break
        out += m.group(1).split()
    return out


def layout_path() -> Path:
    return ROOT / os.environ.get("OSR_LAYOUT", "data/layout-v2.tsv")


def digest(*parts) -> str:
    """A hash of strings, bytes, and lists of them; different arguments have different texts."""
    h = hashlib.sha256()

    def add(x) -> None:
        if isinstance(x, (list, tuple)):
            h.update(b"[%d:" % len(x))
            for y in x:
                add(y)
        else:
            b = x if isinstance(x, bytes) else x.encode()
            h.update(b"%d:" % len(b))
            h.update(b)

    add(parts)
    return h.hexdigest()


# ---------------------------------------------------------------- compiled modules

def lemmas_only(module: str) -> bool:
    """Modules with lemmas for proofs, and the proofs of rules.  What the export evaluates or unfolds (rules, heads,
    lists of heads) is elsewhere, in the section's own modules, or in what the heads import (`Plan.refresh`)."""
    parts = module.split(".")
    return ("Toolkit" in parts[-1] or "Toolkit" in parts or parts[1:2] == ["MappingEvidence"]
            or (parts[1:2] == ["Rubi"] and parts[-1].startswith("Proofs")))


OUTPUTS = re.compile(rb'"outputs":\s*(\{[^{}]*\})')
SUFFIX = {"r": ".ir", "o": ".olean", "rs": ".ir.sig"}


class Compiled:
    """The hashes of one module's compiled files: `public` (what other modules see: `.olean` with the axioms of
    its theorems, and the code) and `full` (also the proofs and docstrings)."""

    def __init__(self, base: Path):
        """`base`: the path without an extension."""
        found = []
        stamp = None
        for ext in (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"):
            with contextlib.suppress(FileNotFoundError):
                s = os.stat(f"{base}{ext}")
                found.append((ext, s.st_size))
                stamp = max(stamp or 0, s.st_mtime_ns)
        self.built = bool(found) and found[0][0] == ".olean"
        recorded = self.recorded(base, stamp) if self.built else None
        # The hashes by extension.
        self.unrecorded = self.built and (recorded is None or set(recorded) != {e for e, _ in found})
        if self.unrecorded:
            recorded = {}
            for ext, _ in found:
                with open(f"{base}{ext}", "rb") as f:
                    recorded[ext] = "content " + hashlib.file_digest(f, "sha256").hexdigest()
        rows = [f"{ext} {size} {recorded[ext]}" for ext, size in found]
        self.full = digest(rows)
        self.public = digest([r for r in rows if not r.startswith((".olean.server", ".olean.private"))])

    @staticmethod
    def recorded(base: Path, stamp: int) -> dict[str, str] | None:
        """The hashes in Lake's record, unless a compiled file is newer than it."""
        try:
            with open(f"{base}.trace", "rb") as f:
                if os.fstat(f.fileno()).st_mtime_ns < stamp:
                    return None
                head = f.read(1 << 12)
            out = json.loads(OUTPUTS.search(head).group(1))
            files = list(out["o"]) + [out[k] for k in ("r", "rs") if k in out]
        except (OSError, ValueError, AttributeError, KeyError):
            return None
        return {"." + name.split(".", 1)[1]: name.split(".", 1)[0] for name in files}


def external_key(module: str) -> str:
    """Lake's hashes for a module of another package: of what it was built from, and of its compiled files."""
    for lib in sorted((ROOT / ".lake" / "packages").glob("*/.lake/build/lib/lean")):
        base = lib / Path(*module.split("."))
        if base.with_name(base.name + ".olean").exists():
            built = ""
            with contextlib.suppress(OSError):
                m = re.search(rb'"depHash":\s*"([0-9a-f]+)"', Path(f"{base}.trace").read_bytes())
                built = m.group(1).decode() if m else ""
            return f"{built} {Compiled(base).full}"
    return "missing"


# ---------------------------------------------------------------- the tables

def table_rows(path: Path) -> list[list[str]]:
    """As `OSRText.tableRows`."""
    text = path.read_bytes().decode().replace("\r", "")
    return [line.split("\t") for line in text.split("\n") if line and not line.startswith("#")]


class Section:
    """The rows of one stated module, with what the tables say about them."""

    def __init__(self, stated: str):
        self.stated = stated
        self.rows: list[list[str]] = []
        self.facts: list[list[str]] = []

    @property
    def ids(self) -> list[str]:
        return [r[0] for r in self.rows]

    @property
    def rules(self) -> list[str]:
        return [r[4] for r in self.rows]

    def modules(self) -> set[str]:
        return {self.stated, *(r[3] for r in self.rows)}


# The endings of the names that discovery looks up for a rule (`OSRExport/Discovery.lean`: `candidates`,
# `offCutThinName`, `noCommonDomainName`, `heads`).
def candidate_names(rule: str) -> list[str]:
    return rule_names.proof_names(rule) + [
        f"{rule}_branch_cuts_thin_real", f"{rule}_no_common_real_domain", f"{rule}.heads",
        f"{rule}_covered_by_variants_real", f"{rule}_covered_by_variants_complex",
        f"{rule}_condition_range_exact_real", f"{rule}_condition_range_exact_complex"]


def read_sections() -> list[Section]:
    """The sections in the order of the export: by the first row of each."""
    sections: dict[str, Section] = {}
    shared, notes = rule_notes.split_table(ROOT / "data/rule-notes.tsv")
    exact_ranges = {rid: [r, c] for rid, kind, _, r, c, _ in table_rows(ROOT / "data/condition-ranges.tsv")
                    if kind == "*" and "exact, proved" in (r, c)}
    others = []
    for name in ("no-instance", "no-common-domain"):
        by_id: dict[str, list[list[str]]] = {}
        for row in table_rows(ROOT / f"data/{name}.tsv")[1:]:
            by_id.setdefault(row[0], []).append(row)
        others.append(by_id)
    for row in table_rows(layout_path())[1:]:
        if len(row) != 6:
            raise SystemExit(f"export: a row of the layout has {len(row)} fields, expected 6: {row}")
        s = sections.setdefault(row[2], Section(row[2]))
        s.rows.append(row)
        # A shared text that is not defined is an error in the exporter.
        texts = [([shared[c]] if c in shared else ["undefined", c]) if c.startswith("=") else c
                 for c in notes.get(row[0], [])]
        s.facts.append([json.dumps([texts, *(o.get(row[0], []) for o in others), exact_ranges.get(row[0], [])])])
    return list(sections.values())


# ---------------------------------------------------------------- the store

class Store:
    """The parts on disk.  `index[name]` is `[key, hash of the content]`."""

    def __init__(self, path: Path, full: bool):
        self.path = path
        path.mkdir(parents=True, exist_ok=True)
        self.lock = open(path / "lock", "w")
        fcntl.flock(self.lock, fcntl.LOCK_EX)
        self.index: dict[str, list[str]] = {}
        if not full:
            with contextlib.suppress(OSError, ValueError):
                self.index = json.loads((path / "index.json").read_text())
        self.loaded: dict[str, bytes] = {}

    def get(self, name: str, key: str) -> bytes | None:
        """The content of a part made from `key`, or None."""
        entry = self.index.get(name)
        if not entry or entry[0] != key:
            return None
        if name not in self.loaded:
            try:
                data = (self.path / name).read_bytes()
            except OSError:
                return None
            if hashlib.sha256(data).hexdigest() != entry[1]:
                return None
            self.loaded[name] = data
        return self.loaded[name]

    def put(self, name: str, key: str, data: bytes) -> None:
        target = self.path / name
        target.parent.mkdir(parents=True, exist_ok=True)
        tmp = target.with_name(target.name + ".tmp")
        tmp.write_bytes(data)
        tmp.replace(target)
        self.index[name] = [key, hashlib.sha256(data).hexdigest()]
        self.loaded[name] = data

    def save(self) -> None:
        tmp = self.path / "index.tmp"
        tmp.write_text(json.dumps(self.index))
        tmp.replace(self.path / "index.json")

    def prune(self, wanted: set[str]) -> None:
        """Remove the parts of sections that are gone."""
        self.index = {k: v for k, v in self.index.items() if k in wanted}
        self.save()
        for kind in ("rules", "status", "cases"):
            for p in (self.path / kind).glob("*"):
                if f"{kind}/{p.name}" not in wanted:
                    p.unlink()


# ---------------------------------------------------------------- the plan

class Plan:
    """The keys of all parts as things are now, and which parts are out of date."""

    def __init__(self, store: Store):
        self.store = store
        self.sections = read_sections()
        roots = aggregate.osr_modules()
        exporter = [aggregate.module_name(p) for d in ("OSRExport", "OSRText") for p in sorted((ROOT / d).glob("*.lean"))]
        self.compiled: dict[str, Compiled] = {}
        self.parsed: dict[str, list[str]] = {}
        for m in roots + exporter:
            self.read_compiled(m)
        self.sources = [(p, (ROOT / p).read_bytes()) for p in
                        [*CODE, *(str(Path(*m.split(".")).with_suffix(".lean")) for m in sorted(exporter))]]
        self.dylibs = sorted((p.name, p.read_bytes()) for p in (ROOT / ".lake/build/lib").glob("libOSR_OSRText.*")
                             if p.suffix in (".dylib", ".so", ".dll"))
        self.external: dict[str, str] = {}
        self.tables = [(p, (ROOT / p).read_bytes()) for p in TABLES] + [("layout", layout_path().read_bytes())]
        try:
            self.names = json.loads(store.get("names", "names") or b"{}")
        except ValueError:
            self.names = {}
        self.refresh()

    def read_compiled(self, m: str) -> None:
        self.compiled[m] = Compiled(BUILD / Path(*m.split(".")))
        if not self.compiled[m].built or not (ROOT / Path(*m.split(".")).with_suffix(".lean")).exists():
            raise SystemExit(f"export: {m} is not built (or has no source)")

    def refresh(self) -> None:
        """The keys, from what is known now about the modules' imports and names."""
        code = digest([[a, b] for a, b in self.sources], [[a, b] for a, b in self.dylibs])
        # What each module declares; not of the exporter's own modules.
        self.name_keys: dict[str, str] = {}
        self.stale_names: list[str] = []
        known = set()
        imports: dict[str, list[str]] = {}
        todo = list(self.compiled)
        while todo:
            m = todo.pop()
            if m in imports:
                continue
            if m.split(".")[0] not in ("OSRExport", "OSRText"):
                self.name_keys[m] = digest(code, self.compiled[m].full)
                if self.names.get(m, {}).get("key") == self.name_keys[m]:
                    known.add(m)
                else:
                    self.stale_names.append(m)
            if m in known:
                found = self.names[m]["imports"]
            else:
                # Only until the exporter has read the compiled module.
                if m not in self.parsed:
                    self.parsed[m] = imports_of(ROOT / Path(*m.split(".")).with_suffix(".lean"))
                found = self.parsed[m]
            imports[m] = sorted({x for x in found if x.split(".")[0] not in TOOLCHAIN})
            for x in imports[m]:
                if x.split(".")[0] in ("OSR", "OSRExport", "OSRText", "OSRTest"):
                    # A module that the library's list leaves out, but that one of its modules imports.
                    if x not in self.compiled:
                        self.read_compiled(x)
                    todo.append(x)
                elif x not in self.external:
                    self.external[x] = external_key(x)
        self.library = sorted(self.name_keys)
        self.stale_names.sort()
        self.code = code
        self.imports = imports
        # Where the rules, the heads, and the names that discovery looks for are declared.
        self.places: dict[str, list[str]] = {}
        self.rule_places: dict[str, list[str]] = {}
        self.head_modules: set[str] = set()
        for m in self.library:
            if m not in known:
                continue
            for line in self.names[m]["names"]:
                kind, n = line.split(" ", 1)
                if kind == "head":
                    self.head_modules.add(m)
                else:
                    (self.rule_places if kind == "rule" else self.places).setdefault(n, []).append(m)
        # The exporter unfolds the heads' meanings: what they are defined with counts with all its files.
        meanings = self.all_imports(self.head_modules | {m for m in imports if m.startswith("OSR.Heads.")})
        # Each module with all it imports.
        self.closure: dict[str, str] = {}
        for m in imports:
            stack = [m]
            while stack:
                x = stack[-1]
                if x in self.closure:
                    stack.pop()
                    continue
                inner = [i for i in imports[x] if i in imports]
                if missing := [i for i in inner if i not in self.closure]:
                    stack += missing
                    continue
                c = self.compiled[x]
                self.closure[x] = digest(x, c.public if lemmas_only(x) and x not in meanings else c.full, imports[x],
                                         [self.closure[i] for i in inner],
                                         [self.external[i] for i in imports[x] if i not in imports])
                stack.pop()
        self.engine = digest(self.code, self.closure["OSRExport.Integration"])
        self.keys = {"names": "names",
                     "tables": digest(self.engine, [[a, b] for a, b in self.tables]),
                     "base": digest(self.code, self.closure["OSRExport.Catalogues"], dict(self.tables)["data/not-migrated.tsv"],
                                    [self.module_key(m) for m in sorted(self.head_modules)])}
        self.found_in: dict[str, set[str]] = {}
        for s in self.sections:
            if s.stated not in self.closure:
                raise SystemExit(f"export: the layout names the stated module {s.stated}, which doesn't exist")
            rules = [[r, *self.rule_places.get(r, ["?"])] for r in s.rules]
            found = [[n, *self.places[n]] for r in s.rules for n in candidate_names(r) if n in self.places]
            declaring = {m for r in rules for m in r[1:] if m != "?"}
            # A proofs module that doesn't exist yet has no proofs; the key has the module's name in the rows.
            own = {m for m in s.modules() if m in self.closure} | declaring | {m for f in found for m in f[1:]}
            self.found_in[s.stated] = own
            ids = [[r[0], r[1], r[2], r[4]] for r in s.rows]
            self.keys["rules/" + s.stated] = digest(
                self.engine, ids, rules, [self.module_key(m) for m in sorted(declaring | {s.stated})])
            self.keys["status/" + s.stated] = digest(
                self.engine, s.rows, s.facts, rules, found, [self.module_key(m) for m in sorted(own)],
                self.tables if any("_covered_by_variants_" in f[0] for f in found) else [])

    def all_imports(self, modules: set[str]) -> set[str]:
        """These modules and all modules of the library that they import, directly or indirectly."""
        seen, todo = set(), list(modules)
        while todo:
            m = todo.pop()
            if m not in seen and m in self.imports:
                seen.add(m)
                todo += self.imports[m]
        return seen

    def check_unchanged(self) -> None:
        """After the exporter ran: what it read is what the keys were made from."""
        for m, c in self.compiled.items():
            if Compiled(BUILD / Path(*m.split("."))).full != c.full:
                raise SystemExit(f"export: {m} was compiled again while the exporter ran; run it again")
        for p, data in [*self.sources, *self.tables]:
            if (layout_path() if p == "layout" else ROOT / p).read_bytes() != data:
                raise SystemExit(f"export: {p} changed while the exporter ran; run it again")

    def module_key(self, m: str) -> str:
        """A module of the section itself: all its files, and what it imports."""
        return digest(m, self.compiled[m].full, self.closure[m])

    def stale(self) -> list[str]:
        """The parts, other than the conformance cases, that have to be written."""
        return [n for n in self.keys if n != "names" and not n.startswith(("cases", "extras"))
                and self.store.get(n, self.keys[n]) is None]

    def cases(self) -> list[str]:
        """The keys of the conformance cases, from the rules and status parts (which must be up to date).  Returns
        the rules that the cases are rewritten with."""
        engine: list[bytes] = []
        self.engine_ids: list[str] = []
        for s in self.sections:
            for r, st in zip(self.records("rules", s), self.records("status", s), strict=True):
                if st[2] == b"1":
                    if not r[2]:
                        raise SystemExit(f"export: {r[0].decode()} has a v1 proof, but is not v1")
                    engine += [r[0], r[2]]
                    self.engine_ids.append(r[0].decode())
        rewriting = digest(self.engine, engine)
        self.keys["extras"] = rewriting
        for s in self.sections:
            self.keys["cases/" + s.stated] = digest(rewriting, [x for r in self.records("rules", s) for x in r[:2]])
        return [n for n in self.keys if n.startswith(("cases/", "extras"))
                and self.store.get(n, self.keys[n]) is None]

    def records(self, kind: str, s: Section) -> list[list[bytes]]:
        name = f"{kind}/{s.stated}"
        data = self.store.get(name, self.keys[name])
        if data is None:
            raise SystemExit(f"export: the part {name} is missing")
        out = [r.split(FIELD) for r in data.split(RECORD)]
        if [r[0].decode() for r in out] != s.ids:
            raise SystemExit(f"export: the part {name} has other rules than the layout")
        return out


# ---------------------------------------------------------------- the files

def fill(shell: bytes, what: str, elements: list[bytes]) -> bytes:
    """Put the elements in place of the array that stands for them."""
    name = f"@@{what}@@".encode()
    pattern = re.compile(b'"' + name + b'A+",(\n +)"' + name + b'B+"')
    m = pattern.search(shell)
    if not m or pattern.search(shell, m.end()):
        raise SystemExit(f"export: the place of the {what} is not there exactly once")
    return b"".join([shell[:m.start()], (b"," + m[1]).join(elements), shell[m.end():]])


def fill_numbers(shell: bytes, numbers: list[int], times: int) -> bytes:
    """Put `numbers` in place of 99901, 99902, …, which must occur `times` times in all."""
    text, n = re.subn(rb"\b999\d\d\b", lambda m: b"%d" % numbers[int(m[0]) - 99901], shell)
    if n != times:
        raise SystemExit(f"export: {n} places for counts, expected {times}")
    return text


def fill_text(shell: bytes, what: str, text: bytes) -> bytes:
    mark = f"@@{what}@@".encode()
    if shell.count(mark) != 1:
        raise SystemExit(f"export: the place of the {what} is not there exactly once")
    return shell.replace(mark, text)


def add(total: list[int], counts: bytes) -> None:
    for i, c in enumerate(counts.split()):
        total[i] += int(c)


def assemble(plan: Plan, out: Path, source_digest: str) -> tuple[int, int]:
    """Write every file of the export to `out`.  Returns the numbers of rules and of fractional-power records."""
    if not re.fullmatch(r"[0-9a-f]{64}", source_digest):
        raise SystemExit("export: the source digest must be 64 hexadecimal digits")
    (out / "conformance").mkdir(parents=True, exist_ok=True)
    mark, real = DIGEST_MARK.encode(), source_digest.encode()

    def write(name: str, *data: bytes) -> None:
        (out / name).write_bytes(b"".join(data).replace(mark, real))

    base = {k: v.encode() for k, v in json.loads(plan.store.get("base", plan.keys["base"])).items()}
    for name, data in base.items():
        if name.startswith("files/"):
            write(name[len("files/"):], data)

    coverage: list[dict] = []
    exact_ranges: list[dict] = []
    rules: list[bytes] = []
    ids: list[bytes] = []
    used: dict[bytes, None] = {}
    arities: dict[bytes, int] = {}
    counts, rows, findings = [0] * 12, [], []
    frac, frac_counts, frac_rows, frac_last = [], [0] * 6, [], b""
    pattern_cases, renamed_cases = [], []
    ends = []
    for s in plan.sections:
        last_section = s is plan.sections[-1]
        records = plan.records("rules", s)
        for i, (r, st, c) in enumerate(zip(records, plan.records("status", s), plan.records("cases", s), strict=True)):
            coverage.extend(json.loads(st[12]))
            exact_ranges.extend(json.loads(st[13]))
            thin = st[1] == b"1"
            at = (10 if last_section and i + 1 == len(records) else 6) + (2 if thin else 0)
            if not r[at] or not r[at + 1]:
                raise SystemExit(f"export: {r[0].decode()}: this form of the rule is not in its part")
            rules.append(b"{" + b",\n   ".join((st[3], r[at], st[4], r[at + 1])) + b"}")
            ids.append(b'"' + r[0] + b'"')
            for u in r[4 if thin else 3].split():
                used.setdefault(u)
            for line in r[5].splitlines():
                u, n = line.split()
                arities[u] = max(arities.get(u, 0), int(n))
            add(counts, st[5])
            rows.append(st[6])
            if st[7]:
                findings.append(st[7])
            if st[8]:
                frac.append(st[8])
                frac_last = st[9]
                add(frac_counts, st[10])
                frac_rows.append(st[11])
            pattern_cases.append(c[1])
            renamed_cases.append(c[2])
        ends.append((s.stated, len(rules)))
    if len(set(ids)) != len(ids):
        raise SystemExit("export: duplicate rule identifiers in the Integration catalogue")
    if frac:
        frac[-1] = frac_last

    table = {r[0]: r[1:] for r in (x.split(FIELD) for x in base["symbols"].split(RECORD))}
    symbols = []
    for k, u in enumerate(used):
        if u not in table:
            raise SystemExit(f"export: {u.decode()} is used by a rule but is neither in the registry nor a head of "
                             "OSR/Heads")
        use, *texts = table[u]
        if use == b"error":
            raise SystemExit(f"export: {texts[0].decode()}")
        text = texts[k + 1 == len(used)]
        if use == b"head":
            text, n = re.subn(rb'"arity": 99999\b', b'"arity": %d' % arities.get(u, 0), text)
            if n != 1:
                raise SystemExit(f"export: the entry of {u.decode()} has {n} arities")
        symbols.append(text)

    # The rules file, and where each section's rules are in it (scripts/validate.py reads this).
    shell = fill(fill(base["shell.osr.json"], "ids", ids), "symbols", symbols).replace(mark, real)
    head, tail = fill(shell, "rules", [b"@@HERE@@"]).split(b"@@HERE@@")
    where, start, position = [], 0, len(head)
    with open(out / "integration.osr.json", "wb") as f:
        f.write(head)
        for stated, end in ends:
            if start:
                position += f.write(b",\n  ")
            size = f.write(b",\n  ".join(rules[start:end]).replace(mark, real))
            where.append(f"{stated}\t{position}\t{size}\n")
            start, position = end, position + size
        f.write(tail)
    (out / "integration.sections.tsv").write_text("section\tstart\tbytes\n" + "".join(where))

    extras = [r.split(FIELD) for r in plan.store.get("extras", plan.keys["extras"]).split(RECORD)]
    cases = pattern_cases + renamed_cases + [e[0] for e in extras[:-1]] + [extras[-1][1]]
    write("conformance/integration.cases.json", fill(base["shell.cases.json"], "cases", cases))
    numbers = [len(rules), len(findings), len(cases), *counts]
    report_json = fill_numbers(base["shell.report.json"], numbers, 16)
    for field, entries in (("variant_coverage", coverage), ("exact_condition_ranges", exact_ranges)):
        if entries:
            member = f',\n  "{field}": {json.dumps(entries)}\n}}\n'
            report_json = report_json.rstrip()[:-1] + member.encode()
    write("integration.report.json", report_json)
    report = fill_numbers(base["shell.report.md"], numbers, 11)
    write("integration.report.md", fill_text(fill_text(report, "rows", b"\n".join(rows)),
                                             "findings", b"\n\n".join(findings)))
    numbers = [len(frac), 0, 0, *frac_counts]
    write("integration.fractional_powers.json",
          fill(fill_numbers(base["shell.fractional.json"], numbers, 7), "records", frac))
    write("integration.fractional_powers.report.md",
          fill_text(fill_numbers(base["shell.fractional.report.md"], numbers, 8), "rows", b"\n".join(frac_rows)))
    return len(rules), len(frac)
