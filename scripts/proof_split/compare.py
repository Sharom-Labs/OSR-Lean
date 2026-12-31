"""Check that splitting preserved source texts and compiled declarations."""

from __future__ import annotations

import json
import re
import subprocess
import tempfile
from pathlib import Path

import builder

from .plan import reach
from .render import without_names, without_sorry
from .source import IMPORT, LAYOUT, LIBRARY, ROOT, File, Stop, read, unused_macros

# -------------------------------------------------------------------------------------------------- before and after

def in_context(file: File, names: set[str] | None = None) -> dict[str, tuple]:
    """Each declaration, with everything in effect where it stands, but without macros that it doesn't use.  Attributes leave out the declarations of the old
    file that this one has no access to (all but `names`)."""
    out = {}
    for i in file.declarations:
        x = file.items[i]
        around, idle = [], unused_macros(file, {i})
        for j, c in enumerate(file.items[:i]):
            if j in idle:
                continue
            if c.kind == "context" and (c.everywhere or set(c.scopes) <= set(x.scopes)):
                text = c.text
                if names is not None and c.code.lstrip().startswith("attribute"):
                    text = without_names(text, names)
                if text:
                    around.append(" ".join(text.split()))
            elif c.kind == "begin" and j in x.scopes:
                around.append(" ".join(c.text.split()))
        if x.name in out:
            raise Stop(f"{x.name} is declared twice")
        out[x.name] = (tuple(around), x.text)
    return out


def rules_and_theorems(layout: str, moved: set[str]) -> dict[str, tuple]:
    """The rows of the layout, without the names of modules in `moved`, and without the module of the proofs."""
    return {c[0]: (c[1], "" if c[2] in moved else c[2], *c[4:])
            for l in layout.splitlines() if len(c := l.split("\t")) > 5 and not l.startswith("#")}


def misplaced(before: str, rows: str, first: dict[str, str], declared: dict[str, set[str]]) -> list[str]:
    """The statements that have moved and whose row names the wrong one of the new modules.  The row of a variant
    that is stated with its proofs names the module with the rule's other statements: it did so before, and has to
    name the part now that states the rule itself.  `first`: which module had a declaration; `declared`: what the
    new modules declare."""
    table = lambda text: [c for l in text.splitlines() if len(c := l.split("\t")) > 5 and not l.startswith("#")]  # noqa: E731
    apart = {c[4] for c in table(before) if c[4] in first and first[c[4]] != c[2]}
    out = []
    for c in table(rows):
        if c[2] in declared and c[4] in first and c[4] not in declared[c[2]]:
            rule = max((n for n in first if c[4].startswith(n) and n != c[4]), key=len, default=None) if c[4] in apart else None
            if rule not in declared[c[2]]:
                out.append(c[4])
    return out


def compare(base: str, compiled: Path | None) -> bool:
    """Whether the files that are new since BASE say exactly what the removed ones said."""
    git = lambda *a: subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, check=True).stdout  # noqa: E731
    base = git("merge-base", base, "HEAD").strip()
    source = lambda f: f.endswith(".lean") and "/Generated/" not in f  # noqa: E731
    before = set(filter(source, git("ls-tree", "-r", "--name-only", base, "OSR", "OSRTest", "OSRExport").split()))
    now = set(filter(source, (str(p.relative_to(ROOT)) for d in ("OSR", "OSRTest", "OSRExport") for p in (ROOT / d).rglob("*.lean"))))
    removed, added = sorted(before - now), sorted(now - before)
    texts, branches = {}, 0
    for f in removed:
        texts[f], n = without_sorry(git("show", f"{base}:{f}"))
        branches += n
    good, theorems, variants, declared = True, 0, 0, {}
    published: set[str] = set()   # private before, and used in several parts now
    first: dict[str, str] = {}   # declaration -> the module that had it
    moved: set[str] = set()
    # a section goes with its `Lemmas`, and a chapter with its `NoInstance`; the shared files can go anywhere outside OSR/Rubi
    place = lambda f: f.rpartition("/")[0].removesuffix("/Lemmas").removesuffix("/NoInstance") if f.startswith("OSR/Rubi/") else f.partition("/")[0]  # noqa: E731
    for folder in sorted(set(map(place, removed))):
        old_files = [read(texts[f]) for f in removed if place(f) == folder]
        new_files = {f: read((ROOT / f).read_text(encoding="utf-8")) for f in added if place(f) == folder}
        have = {f: {x.name for x in n.items if x.kind == "declaration"} for f, n in new_files.items()}
        declared |= have
        needs = {f: {m.replace(".", "/") + ".lean" for _, m, _ in IMPORT.findall((ROOT / f).read_text(encoding="utf-8"))} & new_files.keys()
                 for f in new_files}
        everything = {x.name for o in old_files for x in o.items if x.kind == "declaration"}
        moved |= everything
        first |= {x.name: f[:-5].replace("/", ".") for f, o in zip([f for f in removed if place(f) == folder], old_files)
                  for x in o.items if x.kind == "declaration"}
        reached = {f: set().union(have[f], *(have[g] for g in reach(needs, f))) for f in new_files}
        old: dict[str, tuple[File, tuple]] = {}
        home = {n: f for f, names in have.items() for n in names}
        if len(home) != sum(map(len, have.values())):
            raise Stop(f"{folder}: a name is declared in two files")
        for o in old_files:
            for f in new_files:   # as each part sees it
                found = in_context(o, everything - reached[f])
                old |= {n: v for n, v in found.items() if home.get(n) == f}
            old |= {n: v for n, v in in_context(o).items() if n not in home}
        new = {}
        for f, n in new_files.items():
            new |= in_context(n)
        for n in sorted(old.keys() | new.keys()):
            a, b = old.get(n), new.get(n)
            if a and b and a != b and a[0] == b[0] and re.sub(r"^private ", "", a[1], flags=re.M) == b[1]:
                print(f"  {n}: private before")
                published.add(n)
            elif a != b:
                good = False
                print(f"  {n}: " + ("gone" if not b else "new" if not a else "its text differs" if a[1] != b[1] else
                                    f"other commands are in effect: {[*(set(a[0]) ^ set(b[0]))][:3] or 'their order'}"))
        theorems += sum(bool(re.search(r"^\s*(?:private )?(?:theorem|lemma)\b", v[1], re.M)) for v in old.values())
        variants += len(old)
    rows = LAYOUT.read_text(encoding="utf-8")
    a = rules_and_theorems(git("show", f"{base}:data/layout-v2.tsv"), {f[:-5].replace("/", ".") for f in removed})
    b = rules_and_theorems(rows, set(homes := {f[:-5].replace("/", "."): f for f in added}))
    if a != b:
        good = False
        print(f"  the rules of the layout differ: {sorted(k for k in a.keys() | b.keys() if a.get(k) != b.get(k))[:5]}")
    if wrong := misplaced(git("show", f"{base}:data/layout-v2.tsv"), rows, first, {m: declared[f] for m, f in homes.items()}):
        good = False
        print(f"  the layout names another file for the statements of {wrong[:5]}")
    if missing := {m for l in rows.splitlines() if len(c := l.split("\t")) > 5
                   for m in c[2:4] if m.replace(".", "/") + ".lean" in before - now}:
        good = False
        print(f"  the layout names files that are gone: {sorted(missing)[:5]}")
    sizes = [(ROOT / f).read_text(encoding="utf-8").count("\n") for f in added]
    print(f"{len(removed)} files became {len(added)}, the largest with {max(sizes, default=0):,} lines; {len(b):,} rules in the layout; "
          f"{variants:,} declarations, {theorems:,} of them theorems: " + ("same names, statements, and proofs" if good else "NOT the same"))
    if branches:
        print(f"the only difference in the texts: {branches} branches `| (trace_state; sorry)` are gone" if good else
              f"{branches} branches `| (trace_state; sorry)` were left out of the comparison")
    if compiled and removed:
        good &= compare_compiled(compiled, removed, added, published)
    return good


DUMP = """import Lean
open Lean Elab Command
def isMatcher : Name → Bool
  | .str _ s => s.startsWith "match_" || s.startsWith "_sparseCasesOn_"
  | _ => false
def isProof : Name → Bool
  | .str _ s => s.startsWith "_proof_"
  | _ => false
partial def inside (helpers : Std.HashMap Name ConstantInfo) (e : Expr) : Expr := e.replace fun
  | .const n us => helpers[n]?.bind fun c =>
    -- of a proof counts what it proves (the public part of a compiled file has only that)
    if isProof n then some (.app (.const `proofOf []) (inside helpers (c.type.instantiateLevelParams c.levelParams us)))
    else c.value?.map fun v => inside helpers (v.instantiateLevelParams c.levelParams us)
  | _ => none
/-- Lean writes such a lemma about `f`, when a proof needs it, into the file of that proof. -/
def isAboutAnother (here : Std.HashSet Name) : Name → Bool
  | .str f s => !here.contains f && (["congr_simp", "eq_def", "eq_unfold"].contains s || (s.startsWith "eq_" && (s.drop 3).isNat))
  | _ => false
/-- Write the constants of the compiled `files` to `out`. -/
def dump (out : String) (files : List String) : IO Unit := do
  let out ← IO.FS.Handle.mk out .write
  for file in files do
    let (data, _) ← readModuleData file
    let here := Std.HashSet.ofArray data.constNames
    -- two definitions of a file share the compiled form of the same `match`, and the proof of the same small fact:
    -- compare what they are, not their names
    let matchers : Std.HashMap Name ConstantInfo := .ofList (data.constants.toList.filterMap fun c =>
      if isMatcher c.name || isProof c.name then some (c.name, c) else none)
    for c in data.constants do
      unless c.name.isInternalDetail || isPrivateName c.name || isAboutAnother here c.name do
        let value := match c with | .defnInfo d => s!"{(inside matchers d.value).hash}" | _ => ""
        out.putStrLn s!"{c.name}\\t{c.levelParams}\\t{c.type.hash}\\t{value}"
"""


def compare_compiled(before: Path, removed: list[str], added: list[str], published: set[str] = frozenset()) -> bool:
    """Whether the compiled files have the same declarations, with the same types, and definitions with the same values."""
    def constants(files: list[Path]) -> dict[str, str]:
        if missing := [f for f in files if not f.exists()]:
            raise Stop(f"not compiled: {missing[0]}")
        with tempfile.TemporaryDirectory() as folder:  # its name also makes the text a new one, which Lean has to run
            out = Path(folder) / "constants"
            literal = lambda x: json.dumps(str(x), ensure_ascii=False)  # noqa: E731
            run = f"run_cmd dump {literal(out)} [{', '.join(map(literal, files))}]\n"
            answer = builder.check({"SplitDump": DUMP + run})["SplitDump"]
            if not answer.ok:
                raise Stop("\n".join(answer.errors)[-1000:] or answer.why)
            return dict(l.split("\t", 1) for l in out.read_text(encoding="utf-8").splitlines())
    a = constants([before / Path(f).with_suffix(".olean") for f in removed])
    b = constants([LIBRARY / Path(f).with_suffix(".olean") for f in added])
    for k in sorted(published & b.keys() - a.keys()):   # the public part of a compiled file has no private lemmas; the texts agree
        print(f"  compiled: {k}: private before")
        del b[k]
    differ = sorted(k for k in a.keys() | b.keys() if a.get(k) != b.get(k))
    for k in differ[:20]:
        print(f"  compiled: {k}: " + ("gone" if k not in b else "new" if k not in a else "differs"))
    print(f"compiled: {len(a):,} constants before, {len(b):,} after, " + (f"{len(differ)} differ" if differ else "same names, types, and definitions"))
    return not differ
