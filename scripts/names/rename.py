#!/usr/bin/env python3
"""Give every declaration, rule id, and file its new name, by the tables of `data/names/`.

    python3 scripts/names/rename.py CHECKOUT             # change the files of a checkout
    python3 scripts/names/rename.py CHECKOUT --check     # change nothing: list old names that are left

It reads names, not lines, so it works on any commit and on a branch that has not landed: a declaration
that the tables do not have (a new variant, a new theorem of a rule) gets its name from the rule's new
name and `styled`.  To bring a branch over, rename the branch *and* the commit it starts from in two
worktrees; the difference between the two is the branch's change under the new names, and applies to the
renamed main (CONTRIBUTING.md, "Names").

It does not run Lean.  `--part K/N` edits only that part of the Lean files (after `--plan`), for a
machine that must not be kept busy; then `--finish` does the other files and moves.
"""
from __future__ import annotations

import argparse
import bisect
import collections
import pickle
import re
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lean_source import IDENT, OPEN, SCOPE, WORD, Source, blank, conclusion, lean_files, signature  # noqa: E402
from resolve import OPEN_SOME, STRUCTURE_FIELDS, Index, Resolver  # noqa: E402
import style  # noqa: E402
from style import styled_theorem, styled_type, styled_value  # noqa: E402

HERE = Path(__file__).resolve().parent
TACTICS = {"subst", "abs", "left", "right", "constructor", "exact", "apply", "norm_num", "ring", "ext", "split"}
# files that rename.py adds, by the note in declarations.tsv: definitions that were repeated in several files
SHARED = {"shared": "OSR.Toolkit.ExpressionAbbreviations", "shared-applies": "OSR.Toolkit.RuleApplicability"}
IMPORT = re.compile(r"^((?:public |private |meta )*import (?:all )?)([\w.]+)[ \t]*$", re.M)
EXTENDS = re.compile(r"\bextends\b(.*?)(?=\bwhere\b|:=|\n\s*\n|\Z)", re.S)
EXPORT = re.compile(rf"^[ \t]*export[ \t]+((?:{WORD})(?:\.(?:{WORD}))*)[ \t]*\(([^)]*)\)", re.M)
RULE_ID = re.compile(r"(?<![\w./])(?:integration\.)?(?:release4173|rubi|source|[a-z])[A-Za-z0-9]*_\w+")
SUFFIX_ID = re.compile(rf"((?:{WORD})(?:\.(?:{WORD}))*)\.id\s*\+\+\s*\"([^\"]*)\"")

# ------------------------------------------------------------------ the names of theorems about a rule
KINDS = {"": "holds_{d}_integer_exponents", "fractional_": "holds_{d}", "v2_": "holds_{d}_integer_exponents",
         "v2fractional_": "holds_{d}"}
CLAIM = re.compile(r"_(fractional_|v2_|v2fractional_|)(counterexample_)?(real|complex)$")
OTHER = {"_no_real_instance": "_no_real_instance", "_no_complex_instance": "_no_complex_instance",
         "_no_common_real_domain": "_no_common_real_domain", "_offCutThin_real": "_branch_cuts_thin_real",
         "_cut": "_branch_cuts_thin_complex", "_thin": "_branch_cuts_thin_complex", "_holdsF": "_holds_of_laws",
         "_reduction": "_holds_of_laws", "_linear": "_holds_of_laws", "_subst": "_holds_of_laws",
         "_substF": "_holds_of_laws", "_by_parts": "_holds_of_laws", "_isolated": "_excluded_points_isolated",
         "_excludedF": "_excluded_points_isolated", "_cutThin": "_branch_cuts_thin_complex"}
VARIANTS = {"offCut": "AwayFromBranchCuts", "complexCoefficients": "AnyCoefficients", "source": "SourceCopy",
            "real_form": "RealForm", "nondeg": "Nondegenerate"}

# Names of Lean and Mathlib that are deprecated, and what the deprecation says to use.
DEPRECATED = [(re.compile(rf"(?<![\w.])(?:{a})(?![\w.'])"), b) for a, b in (
    ("if_true", "ite_true"), ("if_false", "ite_false"), ("if_pos", "ite_eq_left"), ("if_neg", "ite_eq_right"),
    ("dite_cond_eq_true", "dite_eq_left_of_eq_true"), ("push_neg", "push Not"),
    (r"mul_le_one₀ (\S+) (\S+) ([\w.]+)", r"(mul_le_of_le_one_left \2 \1).trans \3"))]


def claim_suffix(end: re.Match) -> str:
    return "_" + ("not_" if end.group(2) else "") + KINDS[end.group(1)].format(d=end.group(3))


def rows(path: Path) -> list[list[str]]:
    lines = [l for l in path.read_text(encoding="utf-8").splitlines() if l and not l.startswith("#")]
    return [l.split("\t") for l in lines[1:]]


class Tables:
    def __init__(self, folder: Path):
        self.folder = folder
        decls = rows(folder / "declarations.tsv")
        self.names = {r[0]: r[1] for r in decls}
        self.shared = {r[0]: SHARED[r[2]] for r in decls if len(r) > 2 and r[2] in SHARED}
        self.repeated = {r[0] for r in decls if len(r) > 2 and r[2] == "repeated"}
        self.ids = {r[0]: r[1] for r in rows(folder / "rule-ids.tsv")}
        self.fields = {r[0]: r[1] for r in rows(folder / "fields.tsv")}
        self.files = {r[0]: r[1] for r in rows(folder / "files.tsv")}
        self.spaces = {r[0]: r[1] for r in rows(folder / "namespaces.tsv")}
        self.modules = {module(a): module(b) for a, b in self.files.items()}

    # -------------------------------------------------------------- namespaces and files
    @staticmethod
    def section(name: str) -> str:
        m = re.fullmatch(r"S(\d+(?:_\d+)*)(List|_y)?", name)
        if not m:
            return name
        return "Section" + "_".join(x.zfill(2) for x in m.group(1).split("_")) + {"List": "Version4_16", "_y": "Y"}.get(m.group(2), "")

    def space(self, old: str) -> str:
        parts = old.split(".")
        for k in range(len(parts), 0, -1):
            head = ".".join(parts[:k])
            if head in self.spaces:
                return ".".join([self.spaces[head], *parts[k:]])
        if parts[:2] == ["OSR", "Rubi"] and len(parts) > 2:
            return ".".join(["OSR.Rubi", self.section(parts[2]), *(p for p in parts[3:] if p != "Helpers")])
        return old

    def file(self, old: str) -> str:
        """The new path of a Lean file; one that the table does not have keeps its last part."""
        if old in self.files:
            return self.files[old]
        parts = old.split("/")
        if parts[:2] == ["OSR", "Rubi"]:
            parts = [re.sub(r"^C(\d+)$", lambda m: "Chapter" + m.group(1).zfill(2), p) if i == 2 else self.section(p)
                     for i, p in enumerate(parts)]
        return "/".join(parts)

    def module(self, old: str) -> str:
        return self.modules.get(old) or module(self.file(old.replace(".", "/") + ".lean"))


def module(path: str) -> str:
    return path.removesuffix(".lean").replace("/", ".")


# ------------------------------------------------------------------ the checkout

class Checkout:
    """What the tool must know about all files before it changes one."""

    def __init__(self, root: Path, tables: Tables):
        self.root, self.tables = root, tables
        self.files = [str(p.relative_to(root)) for p in lean_files(root)]
        number = {module(f): i for i, f in enumerate(self.files)}
        kinds, types, owners, private = {}, {}, collections.defaultdict(int), set()
        public, imports, bases = set(), {}, {}
        self.alias: dict[str, str] = {}
        self.fields: set[str] = set()
        extended: set[str] = set()      # `Laws` of `structure NearLaws … extends Laws I P`
        for f in self.files:
            text = (root / f).read_text(encoding="utf-8")
            source = Source(text)
            imports[module(f)] = [m for _, m in IMPORT.findall(source.code[:60000]) if m in number]
            for d in source.declarations:
                kinds.setdefault(d.name, d.kind)
                owners[d.name] |= 1 << number[module(f)]
                (private if d.private else public).add(d.name)
                if d.kind in ("structure", "class"):
                    for m in STRUCTURE_FIELDS.finditer(source.code, d.at + len(d.short), d.end):
                        self.fields.update(m.group(1).split())
                    if m := EXTENDS.search(source.code, d.at, d.end):
                        extended |= {w.rpartition(".")[2] for w in IDENT.findall(m.group(1))}
                if d.name not in types:
                    sig = signature(source, d)
                    m = IDENT.match(conclusion(" ".join(sig.split()))[1].strip())
                    types[d.name] = m.group() if m else ""
                    if d.name not in tables.names:
                        bases[d.name] = (d.kind, sig, text[d.at:min(d.end, d.at + 1500)])
            for m in EXPORT.finditer(source.code):
                here = source.context(m.start())[0]
                for w in m.group(2).split():
                    self.alias[f"{here}.{w}"] = f"{m.group(1)}.{w}"
        self.index = Index(kinds, types)
        self.index.fields = self.fields
        self.index.alias = {a: b for a, b in self.alias.items() if b in kinds}
        self.owners, self.private = dict(owners), private - public
        sys.setrecursionlimit(20000)
        self.reach: dict[str, int] = {}

        def reach(m: str) -> int:
            if m not in self.reach:
                self.reach[m] = 1 << number[m]
                bits = 1 << number[m]
                for i in imports[m]:
                    bits |= reach(i)
                self.reach[m] = bits
            return self.reach[m]
        for m in number:
            reach(m)
        self.number = number
        style.known.update(style.camel(n.rpartition(".")[2]) for o, n in tables.names.items() if kinds.get(o) not in (None, "theorem", "lemma"))
        self.new = dict(tables.names)
        self.added = {}
        for name, (kind, sig, text) in sorted(bases.items(), key=lambda b: (b[1][0] in ("theorem", "lemma"), b[0])):
            self.new[name] = self.added[name] = self.guess(name, kind, sig, text)
        # Lean names the field of a structure for the one that it extends: `toLaws`
        parents = collections.defaultdict(set)
        for n, kind in kinds.items():
            if kind in ("structure", "class") and n.rpartition(".")[2] in extended:
                parents["to" + n.rpartition(".")[2]].add("to" + self.new[n].rpartition(".")[2])
        self.parents = {a: next(iter(b)) for a, b in parents.items() if b != {a}}
        if several := [a for a in self.parents if len(parents[a]) > 1]:
            raise SystemExit(f"structures that are extended and have the same name, but not the same new one: {several}")
        # the ids of rules that the tables do not have
        layout = root / "data/layout-v2.tsv"
        for line in layout.read_text(encoding="utf-8").splitlines() if layout.exists() else ():
            cells = line.split("\t")
            if len(cells) > 4 and cells[4] in self.added and cells[0] not in tables.ids:
                tables.ids[cells[0]] = "integration." + self.new[cells[4]].rpartition(".")[2]
        self.after = Index({self.new[n]: k for n, k in kinds.items()}, {})
        self.after_owners: dict[str, int] = collections.defaultdict(int)
        self.after_private: dict[str, bool] = {}
        for n in kinds:
            new = self.new[n]
            self.after_owners[new] |= self.owners[n]
            self.after_private[new] = self.after_private.get(new, True) and n in self.private
        for n, home in tables.shared.items():
            if home in number:
                self.after_owners[tables.names[n]] |= 1 << number[home]
        self.after.alias = {}
        # definitions with a name like `HoldsF`, which comments use without the namespace
        self.bare = {}
        for n, new in self.new.items():
            a, b = n.rpartition(".")[2], new.rpartition(".")[2]
            if kinds.get(n) not in (None, "theorem", "lemma") and re.fullmatch(r"[A-Z]\w*[a-z]\w*[A-Z]\w*|CRule|Interp", a) and n.startswith("OSR."):
                self.bare.setdefault(a, set()).add(b)
        self.bare = {a: next(iter(b)) for a, b in self.bare.items() if len(b) == 1 and a not in b}
        # names as prose writes them, with only some of their namespaces, where that means one declaration
        self.brief = {}
        for n, new in self.new.items():
            old, now = n.split("."), new.split(".")
            for k in range(1, len(old)):
                if k > 1 or len(old[-1]) > 7 and re.search(r"[a-z][A-Z]|_", old[-1]):
                    self.brief.setdefault(".".join(old[-k:]), set()).add(".".join(now[-k:]))
        self.brief = {a: next(iter(b)) for a, b in self.brief.items() if len(b) == 1}

    def guess(self, name: str, kind: str, sig: str, text: str) -> str:
        """The new name of a declaration that the tables do not have."""
        space, _, last = name.rpartition(".")
        theorem = kind in ("theorem", "lemma")
        base = next((name[:k] for k in range(len(name), 0, -1)
                     if (k == len(name) or name[k] in "_.") and name[:k] in self.new and k > len(space) + 1), None)
        if not base and space in self.new:       # `rule5.heads`, or a field-like name of a type
            return f"{self.new[space]}.{styled_theorem(last) if theorem else last}"
        if base and self.index.types.get(base, "").endswith("CRule"):
            rest = name[len(base):]
            for old, words in VARIANTS.items():
                rest = re.sub(rf"_{old}(?=_|$)", "_" + words, rest)
            end = CLAIM.search(rest)
            if theorem and end:
                middle, tail = rest[: end.start()], claim_suffix(end)
            elif theorem:
                tail = next((new for old, new in OTHER.items() if rest.endswith(old)), None)
                old = next((o for o in OTHER if rest.endswith(o)), "")
                middle = rest[: len(rest) - len(old)] if tail else ""
                tail = tail or "_" + styled_theorem(rest.strip("_"))
            else:
                middle, tail = rest, ""
            return self.new[base] + "".join(w[:1].upper() + w[1:] for w in middle.split("_")) + tail
        m = re.fullmatch(r"(list)?[rR]ule(\d+)(.*)", last)
        if m and self.index.types.get(name, "").endswith("CRule"):
            sec = self.tables.section(space.split(".")[-1]).removeprefix("Section").removesuffix("Version4_16")
            stem = "Version4_16Rule" if m.group(1) else "Rule"
            return f"OSR.Rubi.rubi{sec}{stem}{int(m.group(2)):03d}" + "".join(w[:1].upper() + w[1:] for w in m.group(3).split("_"))
        c = conclusion(" ".join(sig.split()))[1]
        if theorem:
            new = styled_theorem(last)
        elif kind == "instance":
            new = last
        elif kind in ("structure", "class", "inductive", "class inductive") or re.search(r"(^|→ *)(Prop|Type\b.*|Sort\b.*)$", c):
            new = styled_type(last)
        else:
            new = styled_value(last)
        where = self.tables.space(space)
        return f"{where}.{new}" if where else new


class Seen(Resolver):
    """A resolver that knows which declarations a file can see: its own and those it imports."""

    def __init__(self, index, source, owners, private, reach: int, own: int, context=None, extra: int = 0):
        super().__init__(index, source)
        self.owners, self.private_names, self.reach, self.own = owners, private, reach | extra, own
        self.at = context

    def sees(self, name: str) -> bool:
        if name == self.but:
            return False
        if name not in self.index.names:
            return name in self.index.alias
        own = self.own if (self.private_names.get(name) if isinstance(self.private_names, dict)
                           else name in self.private_names) else self.reach
        return bool(self.owners.get(name, 0) & own)


# ------------------------------------------------------------------ one file
class Edit:
    def __init__(self, checkout: Checkout, path: str):
        self.c, self.path = checkout, path
        self.text = (checkout.root / path).read_text(encoding="utf-8")
        self.source = Source(self.text)
        m = module(path)
        own = 1 << checkout.number[m]
        self.old = Seen(checkout.index, self.source, checkout.owners, checkout.private, checkout.reach[m], own)
        self.edits: dict[tuple[int, int], str] = {}
        self.undecided: list[tuple[int, str]] = []
        self.captured: list[tuple[int, str]] = []
        self.new_scopes()
        self.new = Seen(checkout.after, self.source, checkout.after_owners, checkout.after_private, checkout.reach[m], own,
                        extra=sum(1 << checkout.number[s] for s in SHARED.values() if s in checkout.number))
        self.memo: dict = {}

    # -------------------------------------------------------------- namespaces
    def new_scopes(self) -> None:
        """The new text of `namespace`, `end`, and `open`, and the new context at each position."""
        code, t = self.source.code, self.c.tables
        stack: list[tuple[str, str, str, str]] = []   # keyword, written, old full name, new full name
        events = sorted([(m.start(), 0, m) for m in SCOPE.finditer(code)] + [(m.start(), 1, m) for m in OPEN.finditer(code)],
                        key=lambda e: e[:2])
        spaces, opens = [(0, "", ())], []
        counts: list[int] = []
        ds = self.source.declarations
        self.opens_in = []

        def now(pos):
            spaces.append((pos, next((s[3] for s in reversed(stack) if s[0] == "namespace"), ""), tuple(opens)))
        for pos, what, m in events:
            if what == 1:
                old_space, old_opens = self.source.context(m.start())
                out = []
                a = m.start(1)
                for w in m.group(1).split():
                    full = self.old.space(w, old_space, old_opens)
                    new = w
                    if full:
                        new = t.space(full)
                        if re.match(r"OSR\.Rubi\.S\d", full) and new.startswith("OSR.Rubi."):
                            new = "OSR.Rubi"
                        if new == full:
                            new = w
                    if new not in out:
                        out.append(new)
                    opens_new = new if full else None
                    if opens_new and not m.group(3):   # `open A (b)` opens only `b`
                        if m.group(2) == "in":
                            self.opens_in.append((m.end(), t.space(full) if new == w else new))
                        else:
                            opens.append(t.space(full) if new == w else new)
                if " ".join(out) != " ".join(m.group(1).split()):
                    self.edits[a, m.end(1)] = " ".join(out) + (" " if m.group(1).endswith(" ") else "")
                now(m.end())
                continue
            key, name = m.group(1), m.group(2) or ""
            if key == "end":
                if not stack:
                    continue
                k, written, old, new = stack.pop()
                del opens[counts.pop():]
                if name and name != written and written != name:
                    self.undecided.append((pos, f"end {name} closes {k} {written}"))
                if k == "namespace" and name:
                    self.edits[m.start(2), m.end(2)] = self.relative(stack, new)
                    if not self.edits[m.start(2), m.end(2)]:
                        self.edits[m.start(2) - 1, m.end(2)] = self.edits.pop((m.start(2), m.end(2)))
                now(m.end())
                continue
            if key == "section" and pos < 4000 and "public section" in m.group(0):
                continue
            old = new = ""
            if key == "namespace":
                parent = next((s[2] for s in reversed(stack) if s[0] == "namespace"), "")
                old = (parent + "." if parent else "") + name
                new = t.space(old)
                if re.match(r"OSR\.Rubi\.S\d", old):
                    # rules live in `OSR.Rubi`; a file with lemmas only opens the section's own namespace
                    if any(d.name.startswith(old + ".") and self.c.new[d.name].startswith("OSR.Rubi.rubi") for d in ds):
                        new = "OSR.Rubi"
                rel = self.relative(stack, new)
                if rel:
                    self.edits[m.start(2), m.end(2)] = rel
                else:
                    self.edits[m.start(1), m.end(2)] = "section"
            counts.append(len(opens))
            stack.append((key, name, old, new))
            now(m.end())
        self.spaces = spaces
        self.spans = sorted([(m.start(), m.end(2)) for m in SCOPE.finditer(code) if m.group(2)]
                            + [(m.start(), m.end(1)) for m in OPEN.finditer(code)])
        self.space_at = [s[0] for s in spaces]

    @staticmethod
    def relative(stack, new: str) -> str:
        parent = next((s[3] for s in reversed(stack) if s[0] == "namespace"), "")
        if new == parent:
            return ""
        if not parent or new.startswith(parent + "."):
            return new[len(parent) + 1:] if parent else new
        return "_root_." + new

    def context(self, pos: int) -> tuple[str, tuple[str, ...]]:
        _, space, opens = self.spaces[bisect.bisect_right(self.space_at, pos) - 1]
        for (a, b, _), (_, new) in zip(self.source.opens_in, self.opens_in):
            if a <= pos < b:
                opens = opens + (new,)
        return space, opens

    # -------------------------------------------------------------- names
    def short(self, full: str, pos: int, bound, extra: str) -> str:
        """The shortest way to write `full` that means it at `pos`."""
        space, opens = self.context(pos)
        key = (full, space, opens, extra)
        if key not in self.memo:
            parts = full.split(".")
            out = []
            for k in range(1, len(parts) + 1):
                name = ".".join(parts[-k:])
                q = self.new.lookup(name, space, opens, extra)
                if q and q == (full, k) and not self.ambiguous(name, full, space, opens):
                    out.append(name)
            self.memo[key] = out + ["_root_." + full]
        return next(n for n in self.memo[key] if n.split(".")[0] not in bound)

    def ambiguous(self, name: str, full: str, space: str, opens) -> bool:
        around, opened = self.new.places(space, opens)
        if any(f"{p}.{name}" == full for p in around):
            return False
        return sum(self.new.sees(f"{p}.{name}") for p in opened) + self.new.sees(name) > 1

    def run(self) -> str:
        c, code, ds = self.c, self.source.code, self.source.declarations
        gone = self.drop()
        for d in ds:
            new = c.new[d.name]
            space, _ = self.context(d.at)
            text = new[len(space) + 1:] if space and new.startswith(space + ".") else ("_root_." + new if space else new)
            if text != d.short:
                self.edits[d.at, d.at + len(d.short)] = text
        starts = [d.start for d in ds]

        def place(pos):
            i = bisect.bisect_right(starts, pos) - 1
            if i >= 0 and pos < ds[i].end:
                home, space = c.new[ds[i].name].rpartition(".")[0], self.context(ds[i].at)[0]
                # `def _root_.A.b` in a namespace that is not above `A` does not open `A`
                return self.old.bound(i), home if not space or home.startswith(space + ".") else ""
            return self.old.file_bound, ""
        self.place = place
        heading = max((m.end() for m in IMPORT.finditer(code)), default=0)
        for a, b, full, field in self.old.uses():
            if b <= heading or any(p <= a < q for p, q in self.spans[bisect.bisect_right(self.spans, (a, 1 << 40)) - 1:][:1]):
                continue
            if field:
                if full:
                    new = c.new[full].rpartition(".")[2]
                else:    # the text does not show the type: `data/names/fields.tsv` says what it was in every such place
                    new = c.tables.fields.get((" ." if a < 2 or code[a - 2] in " \n([{⟨," else "x.") + field)
                if new and new != field:
                    self.edits[a, b] = new
            elif full:
                self.name(a, b, full)
            elif code[a:b] in c.number and code[a:b].startswith("OSR."):   # the name of a file, as an argument
                self.edits[a, b] = c.tables.module(code[a:b])
            elif code[a:b] not in TACTICS:
                bound, extra = place(a)
                space, opens = self.context(a)
                q = self.new.lookup(code[a:b], space, opens, extra)
                if q and not self.old.lookup(code[a:b], *self.source.context(a)):
                    self.captured.append((a, code[a:b]))
        self.some(OPEN_SOME)
        self.some(EXPORT)
        for m in re.finditer(r"\(\s*([\w'₀-₉]+)\s*:=", code):   # `(c := …)`: the name of an argument, not of a definition
            self.edits.pop(m.span(1), None)
        for m in re.finditer(r"\bto[A-Z]\w*\b(?!['!?])", code):
            if m.group() in c.parents and m.span() not in self.edits:
                self.edits[m.span()] = c.parents[m.group()]
        self.quoted()
        self.deprecated()
        self.words()
        for a, b in gone:
            self.edits = {k: v for k, v in self.edits.items() if k[1] <= a or k[0] >= b}
            self.edits[a, b] = ""
        for m in IMPORT.finditer(code):
            new = c.tables.module(m.group(2)) if m.group(2) in c.number else m.group(2)
            if new != m.group(2):
                self.edits[m.start(2), m.end(2)] = new
        out, last = [], 0
        for (a, b), new in sorted(self.edits.items()):
            if a < last:
                raise SystemExit(f"{self.path}: two edits at {self.text[a:b]!r}, line {self.text.count(chr(10), 0, a) + 1}")
            out += [self.text[last:a], new]
            last = b
        text = "".join(out) + self.text[last:]
        for home in sorted(self.shares):
            at = list(IMPORT.finditer(blank(text)))
            line = f"\npublic import {home}"
            if line.strip() not in text and at:
                text = text[: at[-1].end()] + line + text[at[-1].end():]
        return text

    def name(self, a: int, b: int, full: str) -> None:
        bound, extra = self.place(a)
        new = self.c.new[full]
        text = self.text[a:b]
        if new == full:
            q = self.new.lookup(text, *self.context(a), extra)
            if q == (full, text.count(".") + 1):
                return
        text = "_root_." + new if text.startswith("_root_.") else self.short(new, a, bound, extra)
        if text != self.text[a:b]:
            self.edits[a, b] = text

    def some(self, pattern: re.Pattern) -> None:
        """`open A (b c)` and `export A (b c)`."""
        for m in pattern.finditer(self.source.code):
            space, opens = self.source.context(m.start())
            full = self.old.space(m.group(1), space, opens)
            if not full:
                continue
            by = collections.defaultdict(list)
            for w in m.group(2).split():
                target = self.c.new.get(f"{full}.{w}", f"{self.c.tables.space(full)}.{w}")
                by[target.rpartition(".")[0]].append(target.rpartition(".")[2])
            word = "export" if pattern is EXPORT else "open"
            text = f"\n{word} ".join(f"{s} ({' '.join(ws)})" for s, ws in by.items())
            for k in [k for k in self.edits if m.start(1) <= k[0] < m.end()]:
                del self.edits[k]
            self.edits[m.start(1), m.end(2) + 1] = text

    def drop(self) -> list[tuple[int, int]]:
        """The definitions that are elsewhere now, with their docstrings."""
        out, self.shares, first = [], set(), set()
        for d in self.source.declarations:
            t = self.c.tables
            if d.name in t.shared:
                self.shares.add(t.shared[d.name])
            elif d.name in t.repeated and t.names[d.name] in first:
                pass
            else:
                first.add(self.c.new[d.name])
                continue
            m = re.compile(r"\n(?=[ \t]*\n|\S)").search(self.source.code, d.at)
            end = m.start() if m else len(self.text)
            start = self.text.rfind("\n", 0, d.at) + 1
            before = self.text[:start].rstrip()
            if before.endswith("-/") and not self.source.code[len(before) - 2: start].strip():
                doc = before.rfind("/--")
                if doc >= 0 and before.find("-/", doc) == len(before) - 2:
                    start = doc
            out.append((start, min(end + 1, len(self.text))))
        return out

    def deprecated(self) -> None:
        for pattern, new in DEPRECATED:
            for m in pattern.finditer(self.source.code):
                self.edits[m.span()] = m.expand(new)

    def quoted(self) -> None:
        """`` `OSR.A.b `` and `_root_.OSR.A.b` of a file that this one does not import: Lean does not complain about the
        first, nor about the second in an alternative of `first`."""
        for m in re.finditer(r"(?:(?<!`)`|\b_root_\.)(OSR\.[\w.?!']*[\w?!'])", self.source.code):
            root = (m.start(1) - len("_root_."), m.end(1))
            if m.group(1) in self.c.new and m.span(1) not in self.edits and root not in self.edits:
                self.edits[m.span(1)] = self.c.new[m.group(1)]

    # -------------------------------------------------------------- comments and strings
    def words(self) -> None:
        """Names and rule ids in comments and strings."""
        c, text, code = self.c, self.text, self.source.code
        for m in SUFFIX_ID.finditer(text):
            if not code[m.start()].strip():
                continue
            bound, extra = self.place(m.start())
            q = self.old.declaration(m.group(1), m.start(), extra)
            i = bisect.bisect_right([d.start for d in self.source.declarations], m.start()) - 1
            if not q or i < 0:
                # a function that adds the word to the id of any rule
                if (word := VARIANTS.get(m.group(2).lstrip("_")) or m.group(2).lstrip("_").capitalize()).isalpha():
                    self.edits[m.start(2), m.end(2)] = word
                else:
                    self.undecided.append((m.start(), m.group()))
                continue
            base, new = c.new[q[0]], c.new[self.source.declarations[i].name]
            base, new = base.rpartition(".")[2], new.rpartition(".")[2]
            self.edits = {k: v for k, v in self.edits.items() if k[1] <= m.start() or k[0] >= m.end()}
            if new.startswith(base) and new != base:
                self.edits[m.start(2), m.end(2)] = new[len(base):]
                self.name(m.start(1), m.end(1), q[0])
            else:
                self.edits[m.start(), m.end()] = f'"integration.{new}"'
        taken = sorted(self.edits)
        begin = [t[0] for t in taken]

        def free(a, b):
            i = bisect.bisect_left(begin, b) - 1
            return i < 0 or taken[i][1] <= a
        spans = []
        for m in re.finditer(r"[^ \n]+", text):
            a, b = m.span()
            if text[a:b] != code[a:b]:
                spans.append((a, b))
        for a, b in spans:
            for m in re.compile(rf"(?:integration\.)?{IDENT.pattern}").finditer(text, a, b):
                s, e = m.span()
                if code[s:e].strip() or not free(s, e):
                    continue
                word = m.group()
                new = self.word(word, s, quoted=text[s - 1:s] == "`" or text[s - 1:s] == "{")
                if new is None and text[s - 1:s] == text[e:e + 1] == "`":
                    new = c.brief.get(word)
                if new and new != word:
                    self.edits[s, e] = new

    def word(self, word: str, pos: int, quoted: bool) -> str | None:
        t = self.c.tables
        if (new := new_id(t, word)):
            return new
        if word in self.c.number:
            return t.module(word)
        full = word if word in self.c.new else None
        if full:
            return self.c.new[full]
        for k in range(word.count("."), 0, -1):
            head = ".".join(word.split(".")[:k])
            if head.startswith("OSR") and head in self.c.new:
                return self.c.new[head] + word[len(head):]
        if word.startswith("OSR.") and word in self.c.index.spaces:
            return t.space(word)
        parts = word.split(".")
        if any(p in self.c.bare for p in parts) and not (quoted and self.old.declaration(word, pos, self.place(pos)[1])):
            return ".".join(self.c.bare.get(p, p) for p in parts)
        if quoted or re.match(r"(?:list)?[rR]ule\d+", word):
            q = self.old.declaration(word, pos, self.place(pos)[1])
            if q:
                rest = ".".join(word.split(".")[q[1]:])
                new = self.short(self.c.new[q[0]], pos, (), "").removeprefix("_root_.")
                return new + ("." + rest if rest else "")
        return None


def new_id(tables: Tables, word: str) -> str | None:
    """The new form of a rule id, written with or without `integration.`."""
    bare = word.removeprefix("integration.")
    new = tables.ids.get("integration." + bare)
    if new and ("_" in bare or bare != word):
        return new if bare != word else new.removeprefix("integration.")
    return None


# ------------------------------------------------------------------ everything that is not Lean
def data_word(c: Checkout, word: str) -> str:
    t = c.tables
    if (new := new_id(t, word)):
        return new
    if word in c.new:
        return c.new[word]
    if word in c.number:
        return t.module(word)
    if word.startswith("OSR.Rubi."):
        base = word
        while "_" in base:
            base = base.rpartition("_")[0]
            if base in c.new:
                if (m := CLAIM.search(word)) and m.start() >= len(base):
                    base = word[: m.start()]
                    if base in c.new:
                        return c.new[base] + claim_suffix(m)
                for old, new in OTHER.items():
                    if word == base + old:
                        return c.new[base] + new
                break
    if re.fullmatch(r"OSR\.Rubi\.C\d+(?:\.S\d\w*(?:\.\w+)*)?", word):   # a file that does not exist (yet)
        return t.module(word)
    if (m := re.fullmatch(r"C(\d+)\.(S\w+)\.(\w+)", word)):   # a unit of data/claims.tsv
        return t.module("OSR.Rubi." + word).removeprefix("OSR.Rubi.")
    for k in range(word.count("."), 0, -1):
        head = ".".join(word.split(".")[:k])
        if head in c.new and head.startswith("OSR"):
            return c.new[head] + word[len(head):]
    if word.startswith("OSR.") and word in c.index.spaces:
        return t.space(word)
    parts = word.split(".")
    if any(p in c.bare for p in parts):
        return ".".join(c.bare.get(p, p) for p in parts)
    return word


TOKEN = re.compile(r"[A-Za-z][\w'?!]*(?:\.[A-Za-z_][\w'?!]*)*")
PATH = re.compile(r"OSR(?:Test|Export|Text)?/[\w/]+\.lean")
FOLDER = re.compile(r"OSR/Rubi/C\d+(?:/S\w+)*(?=[/`'\"\s)*]|$)")


QUOTED = re.compile(r"(?<=`)[A-Za-z][\w'?!]*(?:\.[\w'?!]+)*(?=`)")


def data_text(c: Checkout, text: str, theorems: bool = False, prose: bool = False) -> str:
    text = PATH.sub(lambda m: c.tables.file(m.group()), text)
    text = FOLDER.sub(lambda m: c.tables.file(m.group()), text)
    if prose:
        text = QUOTED.sub(lambda m: c.brief.get(m.group(), m.group()) if data_word(c, m.group()) == m.group() else m.group(), text)
    text = TOKEN.sub(lambda m: data_word(c, m.group()), text)
    if theorems:   # the last column lists each name once
        out = []
        for line in text.split("\n"):
            head, tab, names = line.rpartition("\t")
            out.append(head + tab + " ".join(dict.fromkeys(names.split(" "))) if tab else line)
        text = "\n".join(out)
    return text


HISTORY = ("data/rename-v2.tsv", "data/rename-v2-placement.tsv", "data/names/", "data/rubi-", "data/vendor/", "scripts/names/",
           "scripts/rename_v2/", "CHANGELOG.md", "OSR/ThirdParty/",
           "scripts/work/test_work.py")   # made-up names; `code_edits` changes them


def other_files(root: Path) -> list[str]:
    out = subprocess.run(["git", "-C", str(root), "ls-files"], capture_output=True, text=True, check=True).stdout.split("\n")
    return [f for f in out if f and not f.endswith(".lean") and not f.startswith(HISTORY)
            and Path(f).suffix in (".py", ".md", ".tsv", ".json", ".yml", ".toml", ".html", ".sh", ".jl", "")
            and (root / f).is_file()]


def finish(c: Checkout) -> None:
    from code_edits import apply as code_edits
    root = c.root
    for f in other_files(root):
        path = root / f
        text = path.read_text(encoding="utf-8")
        new = data_text(c, text, theorems=f.endswith("layout-v2.tsv"), prose=f.endswith(".md"))
        if new != text:
            path.write_text(new, encoding="utf-8")
    for home in SHARED.values():
        shutil.copyfile(HERE / (home.rpartition(".")[2] + ".lean"), root / (home.replace(".", "/") + ".lean"))
    moves = [(f, c.tables.file(f)) for f in c.files]
    targets = collections.Counter(b.lower() for _, b in moves)
    if twice := [b for _, b in moves if targets[b.lower()] > 1]:
        raise SystemExit(f"two files would get one name: {sorted(set(twice))[:5]}")
    for a, b in moves:
        if a != b and (root / a).exists():
            (root / b).parent.mkdir(parents=True, exist_ok=True)
            (root / a).rename(root / b)
    for problem in code_edits(root):
        print(problem)
    for folder in sorted((p for p in (root / "OSR").rglob("*") if p.is_dir()), reverse=True):
        if not any(folder.iterdir()):
            folder.rmdir()


def left(root: Path, tables: Tables) -> list[str]:
    """Old names in a checkout: rule ids, full names, modules, and paths that the tables rename."""
    old = {n for n, new in tables.names.items() if n != new and n.count(".") > 1}
    kept = set(tables.names.values())
    modules = {m for m, new in tables.modules.items() if m != new}
    files = set(tables.modules.values())   # `OSR.Toolkit.Algebraic` is a file and was a definition
    out = []
    for f in [str(p.relative_to(root)) for p in lean_files(root)] + other_files(root):
        if f.startswith(HISTORY):
            continue
        for n, line in enumerate((root / f).read_text(encoding="utf-8").split("\n"), 1):
            for m in TOKEN.finditer(line):
                w = m.group().removeprefix("root_.")   # of `_root_.X`
                if new_id(tables, w) or (w in old and w not in kept and w not in files) or w in modules:
                    out.append(f"{f}:{n}: {w}")
            for m in FOLDER.finditer(line):
                out.append(f"{f}:{n}: {m.group()}")
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("checkout", type=Path)
    ap.add_argument("--tables", type=Path, default=HERE.parents[1] / "data" / "names")
    ap.add_argument("--check", action="store_true", help="only list the old names that are left")
    ap.add_argument("--plan", type=Path, help="read the checkout, write what the parts need to this file, and stop")
    ap.add_argument("--part", help="K/N: edit part K of N of the Lean files (needs --use)")
    ap.add_argument("--use", type=Path, help="the file that --plan wrote")
    ap.add_argument("--finish", action="store_true", help="the other files and the moves (needs --use)")
    a = ap.parse_args()
    root = a.checkout.resolve()
    tables = Tables(a.tables)
    if a.check:
        found = left(root, tables)
        print("\n".join(found[:200]))
        print(f"{len(found)} old names left")
        return bool(found)
    c = pickle.loads(a.use.read_bytes()) if a.use else Checkout(root, tables)
    if a.plan:
        a.plan.write_bytes(pickle.dumps(c))
        print(f"{len(c.files)} files, {len(c.index.names)} declarations, {len(c.added)} not in the tables")
        for n, new in list(c.added.items())[:40]:
            print(f"  {n} -> {new}")
        return 0
    if not a.finish:
        k, n = map(int, (a.part or "0/1").split("/"))
        undecided = captured = 0
        for f in c.files[k::n]:
            if f.startswith("OSR/ThirdParty/") and "OSR" not in (root / f).read_text(encoding="utf-8"):
                continue
            e = Edit(c, f)
            text = e.run()
            for what, notes in (("not decided", e.undecided), ("means something else now", e.captured)):
                for pos, w in notes:
                    print(f"{f}:{e.text.count(chr(10), 0, pos) + 1}: {what}: {w}")
            undecided += len(e.undecided)
            captured += len(e.captured)
            if text != e.text:
                (root / f).write_text(text, encoding="utf-8")
        print(f"part {k}/{n}: {undecided} not decided, {captured} mean something else now")
        if a.part:
            return 0
    finish(c)
    print("done; build, and run with --check")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
