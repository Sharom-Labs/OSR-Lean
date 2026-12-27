#!/usr/bin/env python3
"""Split big files of statements or proofs into smaller ones, without changing a statement or a proof.

    python3 scripts/split_proofs.py plan FILE...          show the parts; change nothing
    python3 scripts/split_proofs.py split FILE...         write the parts, and remove the file
    python3 scripts/split_proofs.py by-plan PLAN...       split shared files into the parts that a plan names
    python3 scripts/split_proofs.py imports [FILE...]     shorten the imports of the files, or of all changed ones
    python3 scripts/split_proofs.py check [BASE]          compare the texts with BASE (sharom/main)
    python3 scripts/split_proofs.py check --compiled DIR  and the compiled statements with a copy of the old
                                                          .lake/build/lib/lean in DIR

A big file is slow to build, for one file can't use many cores, and an edit in it makes all below it run again.

**What stays together.**  All declarations of a rule (one section and number): its variants, their proofs, and the
helpers that only they use.  A helper that several parts use goes into a new file of the folder `Lemmas` of the section.
`--shared "Name|What it is about."` names that file; without it, `plan` lists the helpers, and `split` stops.  With
`--shared "Name|What it is about.|helper,helper"`, given several times, they go into several files.  If a rule uses the
theorem of another rule, its part imports the other one's.  A rule with more than 850 lines has its proofs over the reals
in a part of its own.

**Where it cuts.**  The rules are taken in the order of their numbers, and cut into parts of at most about LINES lines
(`--lines`, 500), rather between two kinds of integrands than within one, or fewer where Lean needed long: Lake's logs in `.lake/build` say which steps took over half a second.
`--name OLD=NEW` gives a part a better name than the one that `plan` shows.
Rules that have no proof yet, but whose row names the file, go to the part with their neighbors.

**What a part repeats.**  The namespace, and each section that holds one of its declarations, with the `open`s,
variables, options, local attributes, and macros above that declaration.  A `macro_rules` counts from its place
to the end of the file, unless it is for a `local syntax` of its section, so all parts with something below it repeat it.  Macros that a part does not use are
left out, and so are the names in a local attribute that the part does not have.

**Shared files.**  A file of lemmas has no rules to cut between: what counts is which files use which part, for all of
them are checked again when a statement in it changes.  A plan lists the parts, with paths from the folder of the library (OSR/):

    = OSR/Toolkit/General.lean
    Toolkit/EqualValues | Expressions with equal values wherever they are defined.
     EqualValuesWhereDefined rewriting_holds_of_equal_values

`by-plan` writes the parts and removes the file.  The imports of other files are up to you.

**What goes.**  The last branch of a `first | ... | (trace_state; sorry)`, a rest of the work on a proof.  No proof
takes it, or it would depend on `sorryAx`.  `check` allows this one difference in the texts, and counts it.

**What follows.**  data/layout-v2.tsv, data/claims.tsv, data/names/files.tsv, and the imports of other files.  Then:

    python3 scripts/aggregate.py
    python3 scripts/split_proofs.py imports       builds with Loial; each part begins with all imports of the old file
    loial build --importers PARTS
    python3 scripts/split_proofs.py check
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE / "names")]
import rule_names  # noqa: E402
from lean_source import DECL, IDENT, SCOPE, blank  # noqa: E402

ROOT = HERE.parent
LIBRARY = ROOT / ".lake" / "build" / "lib" / "lean"
LAYOUT, CLAIMS, FILES = (ROOT / "data" / n for n in ("layout-v2.tsv", "claims.tsv", "names/files.tsv"))
LONG = 850         # lines of a part whose proofs over the reals go into a file of their own
SECONDS = 60       # of steps over half a second in Lake's logs, for one part
RULE = re.compile(r"rubi\d+[A-Z]?(?:_\d+[A-Z]?)*(Unreleased|Version4_16)?Rule(\d{3})")
KINDS = ("", "Unreleased", "Version4_16")
IMPORT = re.compile(r"^((?:public |meta )*import (?:all )?)(\S+)(.*)$", re.M)
# Lines at the margin that begin a command; others at the margin (`| pattern => ...`) continue one.
COMMAND = re.compile(r"(?:@\[|/-|--|(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom|noncomputable|"
                     r"private|protected|public|nonrec|partial|unsafe|macro_rules|macro|syntax|notation|infix\w*|local|scoped|open|"
                     r"variable|set_option|attribute|omit|include|section|namespace|end|mutual|universe|elab\w*|example|"
                     r"simproc\w*|deriving|export|declare_\w+|run_cmd|initialize|#\w+)\b)")
EVERYWHERE = re.compile(r"(?:macro|syntax|notation|infix|elab|instance|simproc|export|universe)|attribute \[(?!\s*(?:local|scoped|-))")


class Stop(Exception):
    """Why a file can't be split."""


# ------------------------------------------------------------------------------------------------- reading a file

@dataclass
class Item:
    """A command with the comments and the `... in` above it."""
    kind: str                 # begin, end, context, heading, or declaration
    text: str
    code: str                 # the text without comments and strings
    line: int
    name: str = ""            # full name of a declaration; name of a namespace or section
    scopes: tuple[int, ...] = ()  # the places of the `begin`s around it
    everywhere: bool = False  # a context that outlives its section


@dataclass
class File:
    header: str
    items: list[Item] = field(default_factory=list)

    @property
    def declarations(self) -> list[int]:
        return [i for i, x in enumerate(self.items) if x.kind == "declaration"]


def read(text: str) -> File:
    code = blank(text)
    after = max((m.end() for m in IMPORT.finditer(code)), default=0)
    at, starts, pos = [], [], 0
    for line, plain in zip(text.split("\n"), code.split("\n")):
        if pos >= after and COMMAND.match(line) and (plain[:1].strip() or line.startswith(("/-", "--"))):
            at.append(pos)
        pos += len(line) + 1
    # not the lines within a comment that happen to look like commands
    inside = [m.span() for m in re.finditer(r"/-.*?-/", text, re.S)]
    starts = [p for p in at if not any(a < p < b for a, b in inside)]
    file, wait, stack = File(text[:starts[0]].rstrip()), None, []
    for a, b in zip(starts, [*starts[1:], len(text)]):
        piece, plain = text[a:b].rstrip(), code[a:b].strip()
        begin = a if wait is None else wait
        wait = None
        heading = piece.startswith("/-!")
        if not plain and not heading or re.search(r"\bin$", plain) or re.fullmatch(r"@\[[^\]]*\]", plain):
            if re.fullmatch(r"\s*", text[a + len(piece):b]) and "\n\n" in text[a + len(piece):b] and not plain \
                    and not piece.startswith("/--"):
                pass  # a comment that stands alone still goes with what follows
            wait = begin
            continue
        whole, all_code = text[begin:b].rstrip(), code[begin:b]
        item = Item("context", whole, all_code, text.count("\n", 0, begin) + 1, scopes=tuple(stack))
        scope, declared = SCOPE.match(plain), DECL.match(plain)
        if heading:
            item.kind = "heading"
        elif scope and scope[1] == "end":
            item.kind, name = "end", scope[2] or ""
            if not stack:
                raise Stop(f"line {item.line}: `end` without a beginning")
            if name:
                while stack and file.items[stack[-1]].name != name:
                    stack.pop()
            stack.pop()
        elif scope and scope[1] in ("section", "namespace"):
            item.kind, item.name = "begin", scope[2] or ""
            stack.append(len(file.items))
        elif scope or re.match(r"(?:example|run_cmd|initialize|#)", plain):
            raise Stop(f"line {item.line}: the script does not know how to move `{plain.split()[0]}`")
        elif declared:
            if declared[2] == "instance":
                raise Stop(f"line {item.line}: an instance, which proofs can use without naming it")
            space = ".".join(file.items[s].name for s in stack if file.items[s].text.split()[0] == "namespace")
            short = declared[3]
            full = short.removeprefix("_root_.") if short.startswith("_root_.") else f"{space}.{short}" if space else short
            item.kind, item.name = "declaration", full
        elif re.match(r"(?:theorem|lemma|def|abbrev|instance|noncomputable|private|protected)\b", plain):
            raise Stop(f"line {item.line}: a declaration without a name that the script can read")
        else:
            # `macro_rules` for a `local syntax` of its own section has no use after that section
            own = {w for x in file.items if x.kind == "context" and set(x.scopes) <= set(stack)
                   for w in re.findall(r'local syntax[^"]*"([^"\s]+)', x.text)}
            heads = re.findall(r"^\s*(?:macro_rules\s*)?\| `\((?:\w+\| *)?(\S+)", whole, re.M)
            item.everywhere = bool(EVERYWHERE.match(plain)) and not (heads and own.issuperset(heads))
        file.items.append(item)
    if wait is not None:
        raise Stop(f"the comment at the end belongs to nothing: {text[wait:].strip()[:80]}")
    return file


# ------------------------------------------------------------------------------------------------ what uses what

def key(name: str) -> tuple[int, int] | None:
    """The number of the rule that a name is about: (its list, its number)."""
    m = RULE.search(name)
    return (KINDS.index(m[1] or ""), int(m[2])) if m else None


def uses(file: File) -> dict[int, set[int]]:
    """For each declaration, the other ones of the file that it can use (their places)."""
    ends = defaultdict(set)
    for i in file.declarations:
        parts = file.items[i].name.split(".")
        for k in range(len(parts)):
            ends[".".join(parts[k:])].add(i)

    # `rule.heads` declares something about `rule`: it takes the name of the rule to use it
    all_names = {file.items[i].name for i in file.declarations}
    fields = {i for i in file.declarations if file.items[i].name.rpartition(".")[0] in all_names}

    def named(code: str) -> set[int]:
        found = set()
        for m in IDENT.finditer(code):
            word = m.group().removeprefix("_root_.").split(".")
            known = any(".".join(word[:k]) in ends for k in range(2, len(word) + 1))   # `rule.name`, not every rule's `name`
            if len(word) > 1 and not known and not re.match("[A-Z][a-z]", word[0]):   # `H.name`, with a variable `H`
                found |= {i for k in range(1, len(word)) for i in ends.get(word[k], ()) if i not in fields}
            for k in range(len(word), 0, -1):
                if (places := ends.get(".".join(word[:k]))):
                    found |= places
                    break
        return found

    out = {}
    above: list[int] = []
    for i, x in enumerate(file.items):
        if x.kind == "context":
            above.append(i)
        if x.kind != "declaration":
            continue
        out[i] = named(x.code) - {i}
        for c in above:
            context = file.items[c]
            if not (context.everywhere or set(context.scopes) <= set(x.scopes)):
                continue
            words = set(re.findall(r'"([^"\s]+)"', context.text)) if context.code.lstrip().startswith(("local", "macro", "syntax")) else None
            for d in named(context.code):
                if context.code.lstrip().startswith("attribute"):
                    # A definition of a rule matters only where the rule is named; a lemma can matter anywhere.
                    if key(file.items[d].name) is None:
                        out[i].add(d)
                elif words is None or any(re.search(rf"(?<![\w]){re.escape(w)}(?![\w])", x.code) for w in words):
                    out[i].add(d)
        out[i].discard(i)
        if attribute := re.match(r"\s*@\[([^\]]*)\]", x.code):
            if key(x.name) is None and re.search(r"simp|ext|grind|norm_cast|push_cast|aesop|fun_prop|instance", attribute[1]):
                for j in file.declarations:   # proofs below it can use it without naming it
                    if j > i:
                        out.setdefault(j, set()).add(i)
    return out


def words_of(macro: Item) -> set[str]:
    """The words that a macro or a syntax gives a meaning to; none if this is another command."""
    code = macro.code.strip()
    if re.match(r"(?:local\s+|scoped\s+)?(?:macro|syntax)\b(?!_)", code):
        return {w.strip() for w in re.findall(r'"([^"]+)"', macro.text)[:1]}
    if code.startswith("macro_rules"):
        return set(re.findall(r"^\s*\|\s*`\(tactic\|\s*([\w'?!]+)", macro.text, re.M))
    return set()


def unused_macros(file: File, places: set[int]) -> set[int]:
    """The macros of the file that the declarations at these places don't use, not even through another macro."""
    macros = {i: w for i, x in enumerate(file.items) if x.kind == "context" and (w := words_of(x))}
    names = lambda i: set(re.findall(r"[\w'?!]+", file.items[i].code))  # noqa: E731
    have, used = set().union(*map(names, places)) if places else set(), set()
    while new := {i for i, words in macros.items() if i not in used and words & have}:
        used |= new
        have |= set().union(*map(names, new))
    return macros.keys() - used


def seconds(module: str, file: File) -> dict[int, float]:
    """For each declaration, the time of the steps over half a second in Lake's log."""
    out: dict[int, float] = defaultdict(float)
    try:
        log = json.loads((LIBRARY / (module.replace(".", "/") + ".trace")).read_text())["log"]
    except (OSError, ValueError, KeyError):
        return out
    lines = [(x.line, i) for i, x in enumerate(file.items)]
    for message in log:
        text = message["message"]
        if m := re.match(r"\S+\.lean:(\d+):\d+: ", text):
            owner = max((i for n, i in lines if n <= int(m[1])), default=None)
            out[owner] += sum(float(v) * (0.001 if u == "ms" else 1) for v, u in re.findall(r"took ([\d.]+)(ms|s)\b", text))
    return out


# --------------------------------------------------------------------------------------------------------- the parts

def groups(file: File, use: dict[int, set[int]], rows: set[tuple[int, int]]) -> tuple[dict, dict[int, set]]:
    """(rule -> places of its declarations, helper -> the rules that use it).  A helper of one rule is in its group."""
    of: dict[tuple[int, int], set[int]] = {k: set() for k in rows}
    helpers = []
    for i in file.declarations:
        if (k := key(file.items[i].name)) is not None:
            of.setdefault(k, set()).add(i)
        else:
            helpers.append(i)
    users: dict[int, set] = {h: set() for h in helpers}
    changed = True
    while changed:
        changed = False
        for i, used in use.items():
            mine = {key(file.items[i].name)} if i not in users else users[i]
            for h in used & users.keys():
                if not mine <= users[h]:
                    users[h] |= mine
                    changed = True
    shared = {}
    for h, rules in users.items():
        if not rules:   # used by nothing here: with the declaration that follows
            near = [key(file.items[i].name) for i in file.declarations if i > h and i not in users] or \
                   [key(file.items[i].name) for i in reversed(file.declarations) if i < h and i not in users]
            rules = {near[0]}
        if len(rules) == 1:
            of[next(iter(rules))].add(h)
        else:
            shared[h] = rules
    return of, shared


def cut(keys: list, weight: dict, links: dict[int, set], family: dict) -> list[list]:
    """The rules in parts: near weight 1, few cuts between rules that share something, and few families in one part."""
    n, best = len(keys), {0: (0.0, 0)}
    place = {k: i for i, k in enumerate(keys)}
    spans = [(min(place[k] for k in ks), max(place[k] for k in ks)) for ks in links.values()]
    for b in range(1, n + 1):
        options = []
        for a in range(b):
            w = sum(weight[k] for k in keys[a:b])
            heavy = sum(weight[k] > 0.05 for k in keys[a:b])
            if w > 1.1 and heavy > 1:
                continue
            across = sum(lo < a <= hi for lo, hi in spans)
            mixed = sum(family[x] != family[y] for x, y in zip(keys[a:b], keys[a + 1:b]))
            options.append((best[a][0] + (w ** 2 if w <= 1 else 1 + 4 * (w - 1)) + 0.8 + 0.3 * across + 0.25 * min(mixed, 3), a))
        best[b] = min(options)
    out, b = [], n
    while b:
        a = best[b][1]
        out.insert(0, keys[a:b])
        b = a
    return out


ACTIONS = {"ClosedForm": "InClosedForm", "Reduction": "ByReduction", "Expansion": "ByExpansion", "Rewriting": "ByRewriting",
           "Substitution": "BySubstitution", "ByParts": "ByParts", "Unevaluated": "InUnevaluated"}
TITLE = re.compile(rf"(.+?)({'|'.join(ACTIONS)})(?![a-z])(.*)")


def ranges(keys: list) -> str:
    """`Rules001To051AndVersion4_16Rules002To023`."""
    out = []
    for k, kind in enumerate(KINDS):
        if numbers := [n for g, n in keys if g == k]:
            a, b = min(numbers), max(numbers)
            out.append(f"{kind}Rule{a:03}" if a == b else f"{kind}Rules{a:03}To{b:03}")
    return "And".join(out)


def kinds_of(title: str) -> list[str]:
    """The kinds of the factors in the name of a rule, without their exponents: `TwoLinearPowersOverSqrtQuadratic...` has
    `Linear` and `Quadratic`."""
    title = m[1] if (m := TITLE.fullmatch(title)) else title
    out = []
    for f in re.split(r"Times(?=[A-Z])|Over(?=[A-Z])|(?<=[a-z])And(?=[A-Z])", title.replace("ProductOf", "")):
        before = None
        while f != before:
            before = f
            f = re.sub(r"^(?:Two|Three|Four|Five|One(?=$)|Sqrts?(?:Of)?|(?:Cube|Fourth|Sixth|Eighth)Roots?Of|"
                       r"(?:Fractional|ThreeHalves|FiveHalves|HalfInteger)?Powers?Of|SquareOf|CubeOf|Unary)(?=[A-Z]|$)", "", f)
            f = re.sub(r"(?:Powers?|Squared|Cubed|To[A-Z][a-z]+(?:Halves|Thirds|Fourths|Fifths|Sixths|Half|Third|Fourth))$", "", f)
        f = re.sub(r"^(X|Linear|Binomial|Trinomial|Quadratic|QuadraticBinomial|Polynomial)s$", r"\1", f)
        if f and f not in out:
            out.append(f)
    return out


FUNCTION = re.compile(r"(?:Arc(?:sin|cos|tan|cot|sec|csc)|Sin|Cos|Tan|Cot|Sec|Csc)h?(?![a-z])")


def loosely(titles: list[str]) -> str:
    """What the rules have in common if exponents, and pairs such as sine and cosine, don't count."""
    kinds = [kinds_of(x) for x in titles]
    for simpler in (lambda k: k, lambda k: FUNCTION.sub("@", k), lambda k: FUNCTION.sub("@", k.replace("Binomial", "") if k.startswith("Quadratic") else k)):
        same = [k for k in dict.fromkeys(map(simpler, kinds[0])) if all(k in map(simpler, ks) for ks in kinds)]
        if not same:
            continue
        found = []
        for k in same:
            if "@" in k:
                functions = list(dict.fromkeys(x for ks in kinds for y in ks if simpler(y) == k for x in FUNCTION.findall(y)))
                if len(functions) > 3:
                    return ""
                k = k.replace("@", "Or".join(functions), 1).replace("@", "Or".join(functions))
            found.append(k)
        return "WithPowersOf" + "And".join(found) if any("Power" in x or "Sqrt" in x or "Root" in x for x in titles) else "With" + "And".join(found)
    return ""


def described(names: list[str]) -> str:
    """What the rules have in common, as the names of the files say it: `OfLinearPowerByReduction`."""
    titles = {re.sub(r"(?:Nondegenerate|ListCopy)+$", "", RULE.sub("", n, count=1)) for n in names}
    found = [m for t in titles if (m := TITLE.fullmatch(t))]
    if not found or len(found) < len(titles):
        return loosely(sorted(titles))
    factors = [[f for f in re.split(r"Times(?=[A-Z])|Over(?=[A-Z])", m[1]) if f != "One"] for m in found]
    same = [] if any("ProductOf" in m[1] for m in found) else \
        [f for f in dict.fromkeys(factors[0]) if all(f in x for x in factors)]
    actions = {m[2] for m in found}
    if not same:
        return loosely(sorted(titles)) + (ACTIONS[actions.pop()] if len(actions) == 1 else "")
    return ("Of" + "And".join(same) if same else "") + (ACTIONS[actions.pop()] if len(actions) == 1 else "")


def base_names(names: set[str]) -> list[str]:
    """The rules without their variants."""
    return sorted(n for n in names if not rule_names.variant_of(n, names))


@dataclass
class Part:
    name: str
    places: set[int]
    keys: list = field(default_factory=list)
    about: str = ""            # of a file of shared helpers
    imports: list[str] = field(default_factory=list)  # other parts


def rows_of(module: str, text: str) -> list[list[str]]:
    column = column_of(module)
    return [c for line in text.splitlines() if not line.startswith("#") and len(c := line.split("\t")) > 5 and c[column] == module]


def column_of(module: str) -> int:
    """The column of data/layout-v2.tsv that names such a module: the one of the statements, or the one of the proofs."""
    return 2 if module.rpartition(".")[2].startswith("Stated") else 3


def split_plan(path: Path, lines: int, shared_files: list[str], renamed: dict[str, str] = {}) -> tuple[File, list[Part], dict, list[str]]:
    module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
    text = path.read_text(encoding="utf-8")
    file, notes = read(text), []
    mine = rows_of(module, LAYOUT.read_text(encoding="utf-8"))
    names_of = defaultdict(set)
    for c in mine:
        names_of[key(c[0])].add(c[0].removeprefix("integration."))
    use, took = uses(file), seconds(module, file)
    for i in file.declarations:
        if (k := key(file.items[i].name)) and k not in names_of:   # its row names another file
            names_of[k].add(re.split(r"_(?:not_)?holds|\.|_[a-z]", file.items[i].name.rpartition("OSR.Rubi.")[2])[0])
    of, shared = groups(file, use, {key(c[0]) for c in mine})
    size = {k: sum(file.items[i].text.count("\n") + 2 for i in v) for k, v in of.items()}
    weight = {k: max(size[k] / (0.9 * lines), sum(took[i] for i in v) / SECONDS) for k, v in of.items()}
    family = {k: tuple(sorted({FUNCTION.sub("@", x) for n in names_of[k] for x in kinds_of(RULE.sub("", n, count=1))})) for k in of}
    chunks = cut(sorted(of), weight, shared, family)
    # parts whose rules use each other in both directions become one
    while True:
        at = {k: n for n, ks in enumerate(chunks) for k in ks}
        owner = {i: at[k] for k, v in of.items() for i in v}
        needs = {n: {owner[j] for i in of_part for j in reach(use, i) if j in owner} - {n}
                 for n, of_part in ((n, [i for k in ks for i in of[k]]) for n, ks in enumerate(chunks))}
        circle = next(((a, b) for a in needs for b in reach(needs, a) if a in reach(needs, b) and a != b), None)
        if not circle:
            break
        a, b = sorted(circle)
        chunks[a] = sorted(chunks[a] + chunks.pop(b))
    # a file named after a concept gives its name to its parts, unless the names of the rules say the same
    begin = "Stated" if path.stem.startswith("Stated") else "Proofs"
    concept = path.stem.removeprefix(begin) if not re.search(r"Rules?\d", path.stem) else ""
    if concept in ("Corrected", "OffCutSubstitution") and all(re.search("Corrected|AwayFromBranchCuts", n) for v in names_of.values() for n in v):
        concept = ""
    parts, taken = [], {p.stem for p in path.parent.glob("*.lean")} - {path.stem}
    for ks in chunks:
        rules = base_names(set().union(*(names_of[k] for k in ks)))
        what = described(rules)
        if len(ks) == 1 and len(rules) == 1:
            what = re.sub(r"(?:Nondegenerate|ListCopy)+$", "", RULE.sub("", rules[0], count=1))
        name = f"{begin}{concept}{ranges(ks)}{what}"
        name = renamed.get(name, name)
        if name in taken or name == path.stem:
            factors = [f for f, n in Counter(x for r in rules for x in set(re.split(r"Times(?=[A-Z])|Over(?=[A-Z])|" + "|".join(
                f"{a}(?![a-z]).*" for a in ACTIONS), RULE.sub("", r, count=1))) if x).most_common(1)]
            name = f"{begin}{concept}{ranges(ks)}With{factors[0]}"
        if name in taken:
            raise Stop(f"there is a file {name} already")
        taken.add(name)
        parts.append(Part(name, {i for k in ks for i in of[k]}, ks))
    # shared helpers: with their part if only one uses them
    left = set()
    for h, rules in shared.items():
        homes = {n for n, ks in enumerate(chunks) if rules & set(ks)}
        depends = {j for j in reach(use, h) if j not in shared}
        if len(homes) == 1:
            parts[homes.pop()].places.add(h)
        elif depends:
            home = next(n for n, p in enumerate(parts) if depends & p.places)
            parts[home].places.add(h)
            notes.append(f"{file.items[h].name} uses a rule, so it stays with it in {parts[home].name}")
        else:
            left.add(h)
    left |= {j for h in list(left) for j in reach(use, h) if key(file.items[j].name) is None}
    for p in parts:
        p.places -= left
    if left and not shared_files and all(file.items[h].name.rpartition(".")[2].startswith("provenanceFrom") for h in left):
        shared_files = [*shared_files, "Provenance|Where the rules of this section come from."]
    for spec in shared_files:
        name, about, *which = spec.split("|")
        chosen = left if not which else {h for h in left if any(file.items[h].name.endswith("." + w) for w in which[0].split(","))}
        if not chosen:
            raise Stop(f"--shared {name}: no helper is shared by several parts and still without a file")
        if (path.parent / "Lemmas" / f"{name}.lean").exists():
            raise Stop(f"Lemmas/{name}.lean exists")
        parts.insert(0, Part(f"Lemmas.{name}", chosen, about=about))
        left = left - chosen
    for p in [p for p in parts if sum(file.items[i].text.count("\n") + 2 for i in p.places) > LONG]:
        of_reals = lambda i: re.search(r"_holds_real(?:_|$)", file.items[i].name)  # noqa: E731
        first = {i for i in p.places if of_reals(i) and file.items[i].text.count("\n") > 50}
        first |= {j for i in list(first) for j in reach(use, i) if j in p.places}
        if first and first < p.places and not any(j in p.places - first for i in first for j in use[i]):
            parts.insert(parts.index(p), Part(f"{p.name}OverReals", first))
            p.places -= first
        else:
            notes.append(f"{p.name} is long, and its proofs over the reals don't stand apart")
    where = {i: n for n, p in enumerate(parts) for i in p.places}
    folder = module.rpartition(".")[0]
    for n, p in enumerate(parts):
        p.imports = sorted({f"{folder}.{parts[where[j]].name}" for i in p.places for j in use[i] if where.get(j, n) != n})
    return file, parts, {"use": use, "took": took, "left": left, "module": module}, notes


def reach(use: dict, start) -> set:
    seen, todo = set(), [start]
    while todo:
        for j in use.get(todo.pop(), ()):
            if j not in seen:
                seen.add(j)
                todo.append(j)
    return seen


# ------------------------------------------------------------------------------------------------------- writing

def visible(file: File, parts: list[Part], part: Part) -> set[str]:
    """The names of the old file that a part has: its own, and those that it imports."""
    by = {f"{p.name}": p for p in parts}
    todo, seen = [part], []
    while todo:
        p = todo.pop()
        if p not in seen:
            seen.append(p)
            todo += [by[n] for n in by if any(m.endswith("." + n) for m in p.imports)]
    return {file.items[i].name for p in seen for i in p.places}


def without_names(text: str, gone: set[str]) -> str:
    """An `attribute [...] a b c` command without the names of `gone`; empty if none is left."""
    m = re.match(r"(attribute \[[^\]]*\](?:\]?))(.*)", text, re.S)
    words = m[2].split()
    left = [w for w in words if not any(g == w.removeprefix("_root_.") or g.endswith("." + w) for g in gone)]
    return text if left == words else f"{m[1]} {' '.join(left)}" if left else ""


def render(file: File, parts: list[Part], part: Part) -> str:
    """The text of a part."""
    items, needed, keep = file.items, set(part.places), set(part.places)
    last, idle = max(needed), unused_macros(file, part.places)
    keep |= {i for i, x in enumerate(items) if x.kind == "context" and x.everywhere and i < last and i not in idle}
    needed |= keep
    scopes = {s for i in needed for s in items[i].scopes}
    for i, x in enumerate(items):
        if x.kind == "context" and i not in idle and any(j > i and set(x.scopes) <= set(items[j].scopes) for j in needed):
            keep.add(i)
        if x.kind == "heading":
            # it speaks of what follows, up to the next heading of its scope
            end = next((j for j in range(i + 1, len(items)) if items[j].kind == "heading" and items[j].scopes == x.scopes
                        and level(items[j]) <= level(x)), len(items))
            if any(i < j < end for j in part.places):
                keep.add(i)
    gone = {items[i].name for i in file.declarations} - visible(file, parts, part)
    out, open_now = ["\n".join([file.header.rstrip(), *(f"public import {m}" for m in part.imports)])], []
    for i, x in enumerate(items):
        joined = "\0" if len(out) > 1 and items_joined(file, i) else ""
        if x.kind == "begin" and i in scopes:
            out.append(joined + x.text)
            open_now.append(i)
        elif x.kind == "end":
            if open_now and open_now[-1] == closes(items, i):
                out.append(x.text)
                open_now.pop()
        elif i in keep:
            text = x.text
            if x.kind == "context" and x.code.lstrip().startswith("attribute"):
                text = without_names(text, gone)
            if part.about and x.kind == "heading" and level(x) == 1:
                text = f"/-! # {part.about} -/"
            if text:
                out.append((joined if x.kind == "context" else "") + text)
    return re.sub(r"\n\n\0", "\n", "\n\n".join(out)).rstrip() + "\n"


def items_joined(file: File, i: int) -> bool:
    """Whether a command stands directly below the one before it, without an empty line."""
    a, b = file.items[i - 1], file.items[i]
    return i > 0 and a.line + a.text.count("\n") + 1 == b.line and a.kind in ("context", "begin")


def level(x: Item) -> int:
    m = re.match(r"/-!\s*(#*)", x.text)
    return len(m[1]) or 9


def closes(items: list[Item], end: int) -> int | None:
    """The place of the `begin` that the `end` at this place closes."""
    name = SCOPE.match(items[end].code.strip().split("\n")[-1])[2] or ""   # a `set_option ... in` can stand above it
    around = items[end].scopes
    return next((s for s in reversed(around) if not name or items[s].name == name), None)


def show(path: Path, file: File, parts: list[Part], facts: dict, notes: list[str]) -> None:
    total = sum(facts["took"].values())
    print(f"{path.relative_to(ROOT)}: {path.read_text(encoding='utf-8').count(chr(10)):,} lines, {total:.0f} s in slow steps")
    for p in parts:
        n = render(file, parts, p).count("\n")
        took = sum(facts["took"][i] for i in p.places)
        print(f"  {n:5} lines {took:5.0f} s  {len(p.places):3} declarations  {p.name}"
              + (f"\n{'':20}imports {', '.join(m.rpartition('.')[2] for m in p.imports)}" if p.imports else ""))
    for n in notes:
        print(f"  note: {n}")
    for h in sorted(facts["left"]):
        users = [p.name for p in parts if any(h in facts["use"][i] for i in p.places)]
        print(f"  several parts use {file.items[h].name}: {', '.join(users)}")
    if facts["left"]:
        print('  give them a file: --shared "Name|What it is about."')


SORRY = re.compile(r" \| (?:sorry|\((?:trace_state; *)?sorry\))(?=[ \t]*$)", re.M)


def without_sorry(text: str) -> tuple[str, int]:
    """The text without the branches `| (trace_state; sorry)` at the end of a `first`, and their number."""
    lines, count = text.split("\n"), 0
    for n, line in enumerate(lines):
        if m := SORRY.search(line):
            start = re.match(r"(\s*(?:· )?)first \| ", line)
            if not start:
                raise Stop(f"a `sorry` that is not in a `first` on one line: {line.strip()[:100]}")
            rest, depth, bars = line[start.end():m.start()], 0, 0
            for c in rest:
                depth += (c in "([{⟨") - (c in ")]}⟩")
                bars += c == "|" and depth == 0
            lines[n], count = (line[:start.end()] if bars else start[1]) + rest, count + 1
    return "\n".join(lines), count


def split(path: Path, file: File, parts: list[Part], module: str) -> list[Path]:
    folder, written = module.rpartition(".")[0], []
    texts = {p.name: without_sorry(render(file, parts, p))[0] for p in parts}
    public = {file.items[i].name for p in parts for i in p.places if re.search(r"^\s*(?:@\[[^\]]*\]\s*)?private\b", file.items[i].code, re.M)
              and any(q is not p and i in {j for k in q.places for j in uses_cache[module][k]} for q in parts)}
    for p in parts:
        text = texts[p.name]
        for name in public:   # a helper that another part uses can't be private
            text = re.sub(rf"^private (?=(?:theorem|lemma|def|noncomputable def) {re.escape(name.removeprefix('OSR.Rubi.'))}\b)", "", text, flags=re.M)
        target = path.parent / (p.name.replace(".", "/") + ".lean")
        target.parent.mkdir(exist_ok=True)
        target.write_text(text, encoding="utf-8")
        written.append(target)
    path.unlink()
    for name in sorted(public):
        print(f"  {name} was private and is public now")
    # data/layout-v2.tsv
    home = {k: f"{folder}.{p.name}" for p in parts for k in p.keys}
    out = []
    for line in LAYOUT.read_text(encoding="utf-8").split("\n"):
        c = line.split("\t")
        for n in (2, 3):   # a variant can be stated in the file with its proofs
            if len(c) > 5 and c[n] == module:
                c[n] = home[key(c[0])]
        out.append("\t".join(c))
    LAYOUT.write_text("\n".join(out), encoding="utf-8")
    # data/claims.tsv and data/names/files.tsv: a line for each part
    proofs = [f"{folder}.{p.name}" for p in parts if not p.about]
    repeat(CLAIMS, 0, module.removeprefix("OSR.Rubi."), [m.removeprefix("OSR.Rubi.") for m in proofs])
    repeat(FILES, 1, str(path.relative_to(ROOT)), [m.replace(".", "/") + ".lean" for m in proofs])
    # imports
    declared = {p.name: {file.items[i].name for i in p.places} for p in parts}
    for other in [*(ROOT / "OSR").rglob("*.lean"), *(ROOT / "OSRTest").rglob("*.lean"), *(ROOT / "OSRExport").rglob("*.lean")]:
        text = other.read_text(encoding="utf-8")
        if other in written or "Generated" in other.parts or module not in text:
            continue
        words = set(re.findall(r"[\w'?!]+", IMPORT.sub("", text)))

        def lines_for(m: re.Match) -> str:
            if m[2] != module:
                return m[0]
            named = [n for n, names in declared.items() if any(x.rpartition(".")[2] in words for x in names)]
            return "\n".join(f"{m[1]}{folder}.{n}{m[3]}" for n in named or declared)
        new = IMPORT.sub(lines_for, text)
        seen: set[str] = set()   # two old modules can lead to the same import
        new = "\n".join(l for l in new.split("\n") if not (IMPORT.match(l) and (l in seen or seen.add(l))))
        if new != text:
            other.write_text(new, encoding="utf-8")
            print(f"  imports changed: {other.relative_to(ROOT)}")
    left = subprocess.run(["git", "grep", "-lE", re.escape(module).replace(r"\.", "[./]") + r"(\.lean)?($|[^A-Za-z0-9_])"],
                          cwd=ROOT, capture_output=True, text=True).stdout.split()
    if left := [f for f in left if (ROOT / f).exists()]:
        print(f"  still named in: {', '.join(left)}")
    return written


uses_cache: dict[str, dict[int, set[int]]] = {}


def names(code: str, inside: set[str], full: str) -> bool:
    """Whether the code can mean this declaration: `FieldInterpretation.real` is not `DerivativeLaws.real`,
    and `real` alone is that only in the namespace `DerivativeLaws`.  `inside`: the namespaces around the code, and open ones."""
    parent, _, last = full.rpartition(".")
    for m in re.finditer(rf"(?<![\w']){re.escape(last)}(?![\w'?!])", code):
        q = re.search(r"[\w'?!.]*$", code[:m.start()])[0].removeprefix("_root_.")
        # `h.last`, `(f x).last`, `.last`: what it is about decides; `Namespace.last`: the namespace does
        if parent in inside if not q else not re.match("[A-Z][a-z]", q) or f".{parent}.".endswith(f".{q}"):
            return True
    return False


def split_by_plan(plan: Path) -> list[Path]:
    """Write the parts that a plan names.  Each declaration of the file has to be in one of them."""
    first, *lines = [l for l in plan.read_text(encoding="utf-8").splitlines() if l.strip()]
    path = ROOT / first.removeprefix("= ").strip()
    file = read(path.read_text(encoding="utf-8"))
    library = path.relative_to(ROOT).parts[0]
    parts, where = [], {}
    opened = {n for x in file.items if x.kind == "context" and x.code.lstrip().startswith("open") for n in x.code.split()[1:]}
    around = lambda n: {n[:k] for k, c in enumerate(n) if c == "."}  # noqa: E731
    use = {i: {j for j in js if names(file.items[i].code, opened | around(file.items[i].name), file.items[j].name)}
           for i, js in uses(file).items()}
    for line in lines:
        if not line.startswith(" "):
            name, about = (x.strip() for x in line.split("|"))
            if (ROOT / library / f"{name}.lean").exists():
                raise Stop(f"{name} exists")
            parts.append(Part(name.replace("/", "."), set(), about=about))
            continue
        for word in line.split():
            found = [i for i in file.declarations if f".{file.items[i].name}".endswith(f".{word}")]
            found = [i for i in found if file.items[i].name.count(".") == min(file.items[j].name.count(".") for j in found)]
            if len(found) != 1 or found[0] in where:
                raise Stop(f"{word}: " + ("in two parts" if len(found) == 1 else f"{len(found)} declarations have this name"))
            where[found[0]] = parts[-1]
            parts[-1].places.add(found[0])
    if left := [file.items[i].name for i in file.declarations if i not in where]:
        raise Stop(f"in no part: {', '.join(left)}")
    for p in parts:
        p.imports = sorted({f"{library}.{where[j].name}" for i in p.places for j in use[i] if where[j] is not p})
    needs = {p.name: {m.removeprefix(f"{library}.") for m in p.imports} for p in parts}
    if circle := [n for n in needs if n in reach(needs, n)]:
        raise Stop(f"parts that need each other: {', '.join(circle)}")
    heading = next((x.text for x in file.items if x.kind == "heading"), None)
    written = []
    for p in parts:
        text = render(file, parts, p)
        if heading and heading in text:
            text = text.replace(heading, f"/-! # {p.about} -/")
        elif p.about not in text:   # below the last import, and above the first command
            text = re.sub(r"(\n@\[expose\] public section\n(?:noncomputable section\n)?)", lambda m: f"{m[1]}\n/-! # {p.about} -/\n", text, count=1)
        target = ROOT / library / (p.name.replace(".", "/") + ".lean")
        target.parent.mkdir(exist_ok=True)
        target.write_text(text, encoding="utf-8")
        written.append(target)
    path.unlink()
    repeat(FILES, 1, str(path.relative_to(ROOT)), [str(x.relative_to(ROOT)) for x in written])
    return written


def repeat(table: Path, column: int, old: str, new: list[str]) -> None:
    out = []
    for line in table.read_text(encoding="utf-8").split("\n"):
        c = line.split("\t")
        out += ["\t".join([*c[:column], n, *c[column + 1:]]) for n in new] if len(c) > column and c[column] == old else [line]
    table.write_text("\n".join(out), encoding="utf-8")


# --------------------------------------------------------------------------------------------------------- imports

def loial(files: list[Path], jobs: int, *options: str) -> tuple[bool, dict[str, str]]:
    """Whether Loial builds the files, and the errors of each module that Lean rejects."""
    out = subprocess.run(["nice", "-n", "5", "loial", "build", "--json", f"-j{jobs}", *options, *map(str, files)],
                         cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True).stdout.strip()
    if not out.startswith("{"):
        raise Stop(f"loial did not finish: {out[-500:]}")
    answer = json.loads(out)
    return answer["ok"], {u["module"]: "\n".join(m["data"] for m in u["messages"] if m["severity"] == "error") or str(u["reason"])
                          for u in answer["unfinished"] if u["status"] == "rejected"}


# imports that proofs often need though nothing in the compiled file says so
OFTEN = ("OSR.Toolkit.Syntax", "Mathlib.Tactic.Linter.Style")


def shorten_imports(names: list[str], jobs: int) -> bool:
    """The imports that `just fix-imports` would write, for many files at once, and checked by Loial instead of Lean."""
    import fix_imports as f   # it needs a built library
    files = {f.module_of(p): p for p in ([(ROOT / n).resolve() for n in names] or f.changed())}
    good, errors = loial([*files.values()], jobs)
    if not good:
        raise Stop("the files have to build first: " + "; ".join(f"{m}: {e[:300]}" for m, e in errors.items()))
    first = {m: list(f.g.parse(p.read_text(encoding="utf-8")).imports) for m, p in files.items()}
    settled: set[str] = set()

    def rescues(m: str, new: list) -> list[list]:
        return sorted((imports for _, imports in f.rescues(first[m], new)), key=lambda i: i[-1].module not in OFTEN)
    for _ in range(4):
        texts = {m: p.read_text(encoding="utf-8") for m, p in files.items()}
        headers = {m: f.g.parse(t) for m, t in texts.items()}
        facts = f.survey({m: f.built(m) for m in files}, texts)
        tries = {}
        for m, h in headers.items():
            new = f.plan(m, list(h.imports), facts).imports
            if m not in settled and new != list(h.imports):
                tries[m] = [new, *rescues(m, new)]
        if not tries:
            break
        todo, tried = set(tries), {}
        while todo:
            for m in todo:
                if not tries[m]:   # back to what compiled
                    files[m].write_text(texts[m], encoding="utf-8")
                    settled.add(m)
                    print(f"  {m}: no shorter list of imports compiles")
                else:
                    tried[m] = tries[m].pop(0)
                    files[m].write_text(f.g.render(headers[m], sorted(tried[m], key=f.g.order)), encoding="utf-8")
            good, errors = loial([*files.values()], jobs)
            if good:
                break
            todo = errors.keys() & (tries.keys() - settled)
            for m in todo:   # a tactic that is not needed can name a lemma: the proof doesn't say so, but Lean stops
                have = {i.module for i in tried.get(m, ())}
                graph = facts.graph
                inside = set(graph.members(graph.everything(graph.through([i for i in first[m] if i.module in graph.index]))))
                homes = [{h for h in f.homes(n).values() if h in inside} for n in set(f.UNKNOWN.findall(errors[m]))]
                more = sorted({min(h) for h in homes if h and not h & have})
                # Lean says so itself if an import has to be public
                shown = set(re.findall(r"consider adding `public import (\S+)`", errors[m])) - {i.module for i in tried[m] if i.public}
                if more or shown:
                    new = [*(i for i in tried[m] if i.module not in shown), *(f.g.Import(x, keep=f.KEEP) for x in more if x not in shown),
                           *(f.g.Import(x, public=True) for x in sorted(shown))]
                    tries[m] = [new, *rescues(m, new)]
            if not todo:
                raise Stop("; ".join(f"{m}: {e[:300]}" for m, e in errors.items()))
    for m, p in files.items():
        print(f"  {len(first[m])} imports before, {len(f.g.parse(p.read_text(encoding='utf-8')).imports)} now: {p.relative_to(ROOT)}")
    return not f.check([*files.values()])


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
open Lean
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
def main (files : List String) : IO Unit := do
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
        IO.println s!"{c.name}\\t{c.levelParams}\\t{c.type.hash}\\t{value}"
"""


def compare_compiled(before: Path, removed: list[str], added: list[str], published: set[str] = frozenset()) -> bool:
    """Whether the compiled files have the same declarations, with the same types, and definitions with the same values."""
    program = ROOT / ".lake" / "build" / "split_dump.lean"
    program.write_text(DUMP, encoding="utf-8")

    def constants(files: list[Path]) -> dict[str, str]:
        if missing := [f for f in files if not f.exists()]:
            raise Stop(f"not compiled: {missing[0]}")
        out = subprocess.run(["lake", "env", "lean", "--run", str(program), *map(str, files)], cwd=ROOT, capture_output=True, text=True)
        if out.returncode != 0:
            raise Stop(out.stderr[-1000:] or out.stdout[-1000:])
        return dict(l.split("\t", 1) for l in out.stdout.splitlines())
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


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0], epilog="See the text at the top of this script.")
    ap.add_argument("command", choices=("plan", "split", "by-plan", "imports", "check"))
    ap.add_argument("files", nargs="*", help="proofs files; for `check`, the commit to compare with")
    ap.add_argument("--lines", type=int, default=500, help="the most lines of a part, unless one rule has more")
    ap.add_argument("--shared", action="append", default=[], metavar='"NAME|TEXT[|HELPERS]"', help="a file for shared helpers")
    ap.add_argument("--name", action="append", default=[], metavar="OLD=NEW", help="another name for a part")
    ap.add_argument("--jobs", type=int, default=3, help="cores for Loial")
    ap.add_argument("--compiled", type=Path, metavar="DIR", help="compiled files from before, for `check`")
    a = ap.parse_args(argv)
    try:
        if a.command == "check":
            return 0 if compare(a.files[0] if a.files else "sharom/main", a.compiled) else 1
        if a.command == "imports":
            return 0 if shorten_imports(a.files, a.jobs) else 1
        if a.command == "by-plan":
            for name in a.files:
                for p in split_by_plan(Path(name).resolve()):
                    print(f"wrote {p.relative_to(ROOT)}: {p.read_text(encoding='utf-8').count(chr(10))} lines")
            return 0
        if a.shared and len(a.files) > 1:
            ap.error("--shared is for one file")
        for name in a.files:
            path = (ROOT / name).resolve()
            file, parts, facts, notes = split_plan(path, a.lines, a.shared, dict(x.split("=") for x in a.name))
            show(path, file, parts, facts, notes)
            if a.command == "split" and len(parts) > 1:
                if facts["left"]:
                    raise Stop("helpers that several parts use have no file yet")
                uses_cache[facts["module"]] = facts["use"]
                for p in split(path, file, parts, facts["module"]):
                    print(f"wrote {p.relative_to(ROOT)}")
    except Stop as e:
        print(f"split_proofs: {name if a.command in ('plan', 'split') else a.command}: {e}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
