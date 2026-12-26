"""Import headers and the import graph: which imports a module needs, given what it uses.

Pure functions, no Lean process and no file access; scripts/fix_imports.py uses them, and
scripts/imports/test_graph.py tests them.  The rules for what an import makes visible are those of
`lake shake` (Lake/CLI/Shake.lean, `addTransitiveImps`).
"""
from __future__ import annotations

import re
from typing import NamedTuple

PUBLIC, PRIVATE, PUBLIC_META, META = "public", "private", "public meta", "meta"
KINDS = (PUBLIC, PRIVATE, PUBLIC_META, META)
ANY = "any"  # a name in the text: any import that brings its module will do
UMBRELLA = "OSR.Toolkit.MathlibImports"
FEW = 5  # a header with more modules of Mathlib than this imports UMBRELLA instead
RULE_MODULE = re.compile(r"OSR\.Rubi\.Chapter\d+\.Section\w+\.(?:Stated|Proofs|RuleLemmas)\w*$")


class Import(NamedTuple):
    module: str
    public: bool = False
    meta: bool = False
    all: bool = False
    keep: str = ""  # its comment `-- shake: keep ...`

    @property
    def kind(self) -> str:
        return (PUBLIC_META if self.meta else PUBLIC) if self.public else (META if self.meta else PRIVATE)

    def __str__(self) -> str:
        words = [w for w, on in (("public", self.public), ("meta", self.meta), ("import", True), ("all", self.all)) if on]
        return " ".join([*words, self.module, *([self.keep] if self.keep else [])])


def of_kind(module: str, kind: str) -> Import:
    return Import(module, "public" in kind, "meta" in kind)


def order(i: Import) -> tuple:
    """Public imports first, then by name."""
    return (not i.public, i.meta, i.module, i.all)


# ---------------------------------------------------------------------------------------------- headers

LINE = re.compile(r"[ \t]*(public\s+)?(meta\s+)?import\s+(all\s+)?([^\s]+)[ \t]*(--[^\n]*)?(?:\n|$)")
BLANK = re.compile(r"[ \t]*\n|[ \t]*--[^\n]*(?:\n|$)")
MODULE = re.compile(r"[ \t]*module\b[ \t]*(--[^\n]*)?(?:\n|$)")


class Header(NamedTuple):
    before: str  # everything before the first import: comments and `module`
    imports: tuple[Import, ...]
    after: str  # everything after the last import
    is_module: bool
    keep_all: bool  # `module -- shake: keep-all`


def parse(text: str) -> Header:
    """Split a source file at its imports.  Comments between imports go before them."""
    at, before, pending, imports = 0, "", "", []
    is_module = keep_all = False
    while at < len(text):
        if m := MODULE.match(text, at) if not is_module and not imports else None:
            is_module, keep_all = True, "shake: keep-all" in (m[1] or "")
        elif m := LINE.match(text, at):
            note = (m[5] or "").strip()
            imports.append(Import(m[4], bool(m[1]), bool(m[2]), bool(m[3]), note if "shake: keep" in note else ""))
            # what stood between two imports is kept if it says something
            before += "" if len(imports) > 1 and not pending.strip() else pending
            if note and "shake: keep" not in note:
                before += note + "\n"
            pending, at = "", m.end()
            continue
        elif m := BLANK.match(text, at):
            pass
        elif text.startswith("/-", at) and not text.startswith(("/-!", "/--"), at):
            depth, end = 1, at + 2
            while depth and end < len(text):
                step = 1 if text.startswith("/-", end) else -1 if text.startswith("-/", end) else 0
                depth, end = depth + step, end + (2 if step else 1)
            end = text.find("\n", end) + 1 or len(text)
            pending, at = pending + text[at:end], end
            continue
        else:
            break
        pending, at = pending + m[0], m.end()
    if not imports:  # the imports go after `module`, or after the first comment
        lines = pending.splitlines(keepends=True)
        n = next((n for n, line in enumerate(lines) if MODULE.fullmatch(line)), None)
        if n is None:
            return Header("", (), text, False, False)
        return Header("".join(lines[:n + 1]) + "\n", (), "".join(lines[n + 1:]) + text[at:], True, keep_all)
    return Header(before, tuple(imports), pending + text[at:], is_module, keep_all)


def render(h: Header, imports: list[Import]) -> str:
    """The file of `h` with these imports, sorted, as a `module`."""
    before = h.before
    if not h.is_module:
        before = "module\n\n" + before
    after = h.after.lstrip("\n")
    lines = "".join(f"{i}\n" for i in sorted(set(imports), key=order))
    return before + (lines + "\n" if lines else "") + after


# ------------------------------------------------------------------------------------------------- graph

Reach = tuple[int, int, int, int]  # one bit set of modules per kind, in the order of KINDS
NOTHING: Reach = (0, 0, 0, 0)


def join(a: Reach, b: Reach) -> Reach:
    return tuple(x | y for x, y in zip(a, b))


class Graph:
    """The modules with their imports, each after the modules that it imports."""

    def __init__(self, modules: list[tuple[str, list[Import]]]):
        self.names = [m for m, _ in modules]
        self.index = {m: n for n, m in enumerate(self.names)}
        self.imports: list[list[Import]] = [i for _, i in modules]
        self.reach: list[Reach] = []
        for n, used in enumerate(self.imports):
            assert all(self.index[i.module] < n for i in used), f"{self.names[n]} comes before an import"
            self.reach.append(self.through(used))

    def add(self, seen: Reach, i: Import) -> Reach:
        """What a module sees that saw `seen` and now imports `i` too."""
        j = self.index[i.module]
        bit, (pub, priv, mpub, mpriv) = 1 << j, self.reach[j]
        a, b, c, d = seen
        if i.public and not i.meta:
            a |= bit | pub
        if not i.public and not i.meta:
            b |= bit | pub | (priv if i.all else 0)
        if i.public:
            c |= mpub | (bit | pub if i.meta else 0)
        else:
            if i.meta:
                d |= bit | pub | mpub
            d |= mpub | (mpriv if i.all else 0)
        return a, b, c, d

    def through(self, imports) -> Reach:
        seen = NOTHING
        for i in imports:
            seen = self.add(seen, i)
        return seen

    def sees(self, seen: Reach, module: str, kind: str) -> bool:
        """Whether a use of this kind finds the module: a private use also finds a public import."""
        bit = 1 << self.index[module]
        if kind == ANY:
            return bool(self.everything(seen) & bit)
        k = KINDS.index(kind)
        return bool((seen[k] | (seen[k - 1] if k % 2 else 0)) & bit)

    def everything(self, seen: Reach) -> int:
        return seen[0] | seen[1] | seen[2] | seen[3]

    def members(self, bits: int) -> list[str]:
        out = []
        while bits:
            low = bits & -bits
            out.append(self.names[low.bit_length() - 1])
            bits ^= low
        return out

    def importers(self, module: str) -> list[int]:
        """The modules that depend on `module` in any way: an import of one of them by `module` is a cycle."""
        found = 1 << self.index[module]
        for n in range(self.index[module] + 1, len(self.names)):
            if any(found >> self.index[i.module] & 1 for i in self.imports[n]):
                found |= 1 << n
        return [self.index[m] for m in self.members(found)][1:]

    def cover(self, needs: set[tuple[str, str]], have: list[Import]) -> list[Import]:
        """`have` and the fewest imports that `needs` (module, kind) requires on top of it: a needed module
        that comes with another needed one gets no import of its own."""
        seen, out = self.through(have), list(have)
        for module, kind in sorted(needs, key=lambda n: (-self.index[n[0]], [*KINDS, ANY].index(n[1]))):
            if not self.sees(seen, module, kind):
                i = of_kind(module, kind)  # ANY becomes a plain import
                out.append(i)
                seen = self.add(seen, i)
        return out


# ---------------------------------------------------------------------------------------------- decision

class Uses(NamedTuple):
    """What a module uses, from scripts/imports/Facts.lean and its text."""
    needs: frozenset[tuple[str, str]]  # (module, kind)
    indirect: frozenset[str] = frozenset()  # modules that give an attribute to a declaration it uses
    namespaces: tuple[tuple[str, ...], ...] = ()  # for each opened namespace, the names that it can mean


def ours(module: str) -> bool:
    return module.partition(".")[0] in ("OSR", "OSRTest")


def builtin(module: str) -> bool:
    return module.partition(".")[0] == "Init"


def wanted(graph: Graph, module: str, uses: Uses, old: list[Import], providers: dict[str, set[str]],
           chosen: set[str] | None = None) -> list[Import]:
    """The imports that `module` should have, from what it uses.  `old`, its imports today, matters in two
    places: imports marked `shake: keep` stay, and a module that gives an attribute to a used declaration
    stays if it is there.  `providers`: the modules that declare something in a namespace.
    If the file opens a namespace that nothing else brings along, the smallest of its providers is imported.
    `chosen` collects these: the choice is only right if `graph` has all modules that could provide it."""
    before = graph.everything(graph.through(old))
    # every file has `Init` without an import
    needs = {n for n in uses.needs if n[0] in graph.index and not builtin(n[0])}
    needs |= {(m, PRIVATE) for m in uses.indirect if ours(m) and m in graph.index and before >> graph.index[m] & 1}
    keep = [i for i in old if i.keep or i.all]

    def settle(have: list[Import]) -> list[Import]:
        found = graph.cover(needs, have)
        for names in uses.namespaces:
            seen = graph.everything(graph.through(found))
            who = [m for n in names for m in providers.get(n, ()) if m in graph.index]
            if who and module not in who and not any(builtin(m) or seen >> graph.index[m] & 1 for m in who):
                size = lambda m: (graph.everything(graph.reach[graph.index[m]]).bit_count(), m)  # noqa: E731
                # a module that imports this one can't be imported by it
                if not (free := [m for m in who if may_import(graph, module, m)]):
                    continue
                best = min(free, key=lambda m: (bool(RULE_MODULE.match(m)), *size(m)))
                needs.add((best, PRIVATE))
                if chosen is not None:
                    chosen.add(best)
                found = graph.cover(needs, have)
        return found

    found = settle(keep)
    others = [i for i in found if not ours(i.module) and not i.meta and i not in keep]
    if len(others) > FEW and UMBRELLA in graph.index and may_import(graph, module, UMBRELLA):
        public = sum(i.public for i in others) > FEW
        found = settle([*keep, Import(UMBRELLA, public)])
    return sorted(found, key=order)


def may_import(graph: Graph, module: str, other: str) -> bool:
    """Whether the import makes no cycle."""
    if module == other:
        return False
    return module not in graph.index or not graph.everything(graph.reach[graph.index[other]]) >> graph.index[module] & 1


def spread(graph: Graph, module: str, imports: list[Import]) -> dict[int, Reach]:
    """What `module` and the modules that depend on it see if `module` has these imports."""
    at = graph.index[module]
    out = {at: graph.through(imports)}
    saved, graph.reach[at] = graph.reach[at], out[at]
    undo = [(at, saved)]
    for n in graph.importers(module):
        out[n] = graph.through(graph.imports[n])
        undo.append((n, graph.reach[n]))
        graph.reach[n] = out[n]
    for n, r in undo:
        graph.reach[n] = r
    return out


def lost(graph: Graph, module: str, old: list[Import], new: list[Import], uses: dict[str, Uses],
         providers: dict[str, set[str]]) -> dict[str, set[str]]:
    """What the modules that import `module` no longer see if its imports change from `old` to `new`: the
    module that is missing -> the modules that use it."""
    then, now = spread(graph, module, old), spread(graph, module, new)
    out: dict[str, set[str]] = {}
    for n in graph.importers(module):
        name = graph.names[n]
        if then[n] == now[n] or name not in uses:
            continue
        for m, kind in uses[name].needs:
            if m in graph.index and graph.sees(then[n], m, kind) and not graph.sees(now[n], m, kind):
                out.setdefault(m, set()).add(name)
        a, b = graph.everything(then[n]), graph.everything(now[n])
        for names in uses[name].namespaces:
            who = sorted({m for x in names for m in providers.get(x, ()) if m in graph.index})
            if who and name not in who and not any(b >> graph.index[m] & 1 for m in who):
                if m := next((m for m in who if a >> graph.index[m] & 1), None):
                    out.setdefault(m, set()).add(name)
    return out


def passed_on(graph: Graph, module: str, old: list[Import], new: list[Import], uses: dict[str, Uses],
              providers: dict[str, set[str]]) -> tuple[list[Import], set[str]]:
    """`new` with the public imports of `old` through which other modules get what they use, and these
    modules.  So a cleaned header breaks no file that relies on the old one."""
    old = [i for i in old if i.module in graph.index]
    kept, relying = list(new), set()
    while missing := lost(graph, module, old, kept, uses, providers):
        m = min(missing)
        bit = 1 << graph.index[m]
        line = next((i for i in sorted(old, key=order) if i.public and i not in kept
                     and graph.everything(graph.add(NOTHING, i)) & bit), None)
        if line is None:  # they got it from this module in a way that no import can keep
            break
        relying |= missing[m]
        kept = [i for i in kept if (i.module, i.meta) != (line.module, line.meta)] + [line]
    return sorted(kept, key=order), relying


# ------------------------------------------------------------------------------------------------- opens

COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)
OPEN = re.compile(r"^[ \t]*(?:open|export)[ \t]+(?:scoped[ \t]+)?([^\n(]*?)[ \t]*(?:\(|\bhiding\b|\brenaming\b|\bin\b|$)", re.M)
NAMESPACE = re.compile(r"^[ \t]*namespace[ \t]+(\S+)", re.M)


def opened(text: str) -> tuple[tuple[str, ...], ...]:
    """For each namespace that the text opens, the full names that it can mean: Lean tries it after every
    prefix of the current namespace and after every open one.  Left out are those that the text itself
    declares further up."""
    text = COMMENT.sub("", text)
    uses = [(m.start(), n.removeprefix("_root_.")) for m in OPEN.finditer(text) for n in m[1].split()]
    own = [(m.start(), m[1]) for m in NAMESPACE.finditer(text)]

    def prefixes(names) -> set[str]:
        return {".".join(n.split(".")[:k]) for n in names for k in range(1, n.count(".") + 2)}

    around, out = prefixes({n for _, n in own + uses}), set()
    for at, n in uses:
        names = {n, *(f"{p}.{n}" for p in around)}
        if not names & prefixes({o for start, o in own if start < at and o not in ("OSR",)}):
            out.add(tuple(sorted(names)))
    return tuple(sorted(out))
