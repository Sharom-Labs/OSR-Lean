"""Which declaration does a name in a Lean file mean?  Without Lean.

`Index` holds the names of a checkout; `Resolver` answers for one file.  Lean's rules, as far as names need
them: the namespaces around the position from the inside out, then the opened namespaces, and `a.b.c`
may be the declaration `a.b` followed by the field `c`.  A name bound nearby (`fun x`, `have x`, `(x : …)`)
hides a declaration.  For `h.foo`, the type that is written for `h` decides, and otherwise `foo` itself
if only one type has it.  `rename.py --ilean` counts where this differs from a build.
"""
from __future__ import annotations

import bisect
import collections
import re

from lean_source import IDENT, WORD, Source, conclusion, signature, signature_end

BINDER_GROUP = re.compile(r"[(\[{⦃]\s*((?:(?:%s)\s+)*(?:%s))\s*:(?!=)\s*((?:%s)(?:\.(?:%s))*)?" % ((WORD,) * 4))
BOUND = re.compile(r"(?<![.\w])(?:fun|λ|∀|∃!?|intro|intros|rintro|ext|funext|let|have|obtain|rcases|cases|induction|with|set|"
                   r"haveI|letI|suffices|filter_upwards|case|next|classical|choose|show|from|rename_i|⨆|⨅|∑|∏|∫|if|match)\b(?!\.)|∀ᶠ|∃ᶠ|[∀∃∑∏∫λ]")
VARIABLE = re.compile(r"^variable\b((?:.*)(?:\n[ \t]+.*)*)", re.M)
STRUCTURE_FIELDS = re.compile(r"(?m)^ {1,3}\(?([\w'?!]+(?: [\w'?!]+)*)(?= *[:({\[])(?! *:=)")
# `value :=` or `value v :=` in `{...}` or after `where`: the field of a structure
FIELD_GIVEN = re.compile(r"(?: [\w'✝]+)* :=")
FIELD_BEFORE = re.compile(r"(?:^[ \t]*|[{,;][ \t]*|\b(?:with|where)[ \t]+)\Z", re.M)
GENERALIZE = re.compile(rf"\bgeneralize\b[^\n]*?=\s*({WORD}(?:,[^\n]*?=\s*{WORD})*)[ \t]*(?:at\b.*)?$", re.M)
STOP = re.compile(r";|·|\[|\bsimp|\bexact\b|\bby_cases\b|\bat\b|:=|=>|↦|,|\bfrom\b|\busing\b|\bin\b|\n|\bby\b|[∈≤<≥>≠]|:")


BRACKET = re.compile(r"[()\[\]{}⟨⟩⦃⦄]")
USE = re.compile(rf"{IDENT.pattern}|(?<![.\s(\[{{⟨,])\.(?:{WORD})(?:\.(?:{WORD}))*|(?<=[\s(\[{{⟨,])\.(?:{WORD})(?:\.(?:{WORD}))*")
FIELDS = re.compile(rf"\.({WORD})")
# Words that are syntax where a tactic can stand, and may be names elsewhere: `left; omega`, but `(left (left e))`.
TACTICS = {"apply", "congr", "exact", "ext", "first", "next", "split", "subst", "swap", "symm", "trans", "left", "right"}
BEFORE_TACTIC = re.compile(r"(?:^|[;|(·]|\bby|=>|<;>)[ \t]*$", re.M)
AFTER_ALONE = re.compile(r"[ \t]*(?:$|[;|)]|<;>)", re.M)
OPEN_SOME = re.compile(rf"^[ \t]*open[ \t]+((?:{WORD})(?:\.(?:{WORD}))*)[ \t]*\(([^)]*)\)", re.M)


def scope_end(code: str, at: int) -> int:
    """The end of the bracket around `at`, or the end of `code`."""
    depth = 0
    for m in BRACKET.finditer(code, at):
        depth += 1 if m.group() in "([{⟨⦃" else -1
        if depth < 0:
            return m.start()
    return len(code) + 1


class Index:
    def __init__(self, declarations: dict[str, str], types: dict[str, str] | None = None):
        """`declarations`: full name -> kind.  `types`: declaration -> the head of its type, as written."""
        self.kinds = declarations
        self.alias: dict[str, str] = {}   # `export A (b)` in the namespace `C`: C.b -> A.b
        self.types = types or {}
        self.fields: set[str] = set()    # of all structures
        self.names = set(declarations)
        self.spaces: set[str] = set()
        for name in declarations:
            parts = name.split(".")
            for i in range(1, len(parts)):
                self.spaces.add(".".join(parts[:i]))
        self.children: dict[str, list[str]] = collections.defaultdict(list)
        for name in declarations:
            head, _, last = name.rpartition(".")
            if head:
                self.children[last].append(name)

    def add_spaces(self, names) -> None:
        self.spaces.update(names)


class Resolver:
    def __init__(self, index: Index, source: Source, hidden: set[str] = frozenset()):
        """`hidden`: names that this file cannot see (private elsewhere, or not imported)."""
        self.index, self.source, self.hidden = index, source, hidden
        self.some = [(m.group(1), set(m.group(2).split())) for m in OPEN_SOME.finditer(source.code)]
        self.file_bound = {w: m.group(2) or "" for v in VARIABLE.finditer(source.code)
                           for m in BINDER_GROUP.finditer(v.group(1)) for w in m.group(1).split()}
        self.memo: dict[tuple, str | None] = {}
        self.but = ""
        self.typed: dict[int, int] = {}   # declaration -> where its type ends
        self.where: dict[tuple, tuple[str, ...]] = {}
        self.locals: dict[int, dict[str, str]] = {}
        self.starts = [d.start for d in source.declarations]
        self.since: dict[int, dict[str, int]] = {}
        self.scopes: dict[int, dict[str, list[tuple[int, int]]]] = {}   # of names bound only by quantifiers and `fun`

    # ------------------------------------------------------------ namespaces
    def space(self, name: str, space: str, opens: tuple[str, ...] = ()) -> str | None:
        """The full name of the namespace that `open name` or a prefix means."""
        if name.startswith("_root_."):
            name = name[7:]
        for p in [*self.around(space), ""]:
            full = f"{p}.{name}" if p else name
            if full in self.index.spaces or full in self.index.names:
                return full
        for o in opens:
            if f"{o}.{name}" in self.index.spaces:
                return f"{o}.{name}"
        return None

    @staticmethod
    def around(space: str) -> list[str]:
        parts = space.split(".") if space else []
        return [".".join(parts[:i]) for i in range(len(parts), 0, -1)]

    def places(self, space: str, opens: tuple[str, ...]) -> tuple[tuple[str, ...], tuple[str, ...]]:
        key = (space, opens)
        if key not in self.where:
            full: list[str] = []
            for o in opens:
                f = self.space(o, space, tuple(full))
                if f and f not in full:
                    full.append(f)
            self.where[key] = (tuple(self.around(space)), tuple(full))
        return self.where[key]

    def declaration(self, name: str, pos: int, extra: str = "", but: str = "") -> tuple[str, int] | None:
        """(full name, number of components of `name` that it takes), the rest being fields."""
        space, opens = self.source.context(pos)
        return self.lookup(name, space, opens, extra, but)

    def lookup(self, name: str, space: str, opens: tuple[str, ...], extra: str = "", but: str = "") -> tuple[str, int] | None:
        """`but`: the declaration whose own type this is, so that it does not exist yet."""
        key = (name, space, opens, extra, but)
        if key not in self.memo:
            self.but = but
            self.memo[key] = self._lookup(name, space, opens, extra)
            self.but = ""
        return self.memo[key]

    def sees(self, name: str) -> bool:
        return (name in self.index.names or name in self.index.alias) and name not in self.hidden and name != self.but

    def _lookup(self, name, space, opens, extra):
        if name.startswith("_root_."):
            full = name[7:].split(".")
            for k in range(len(full), 0, -1):
                if self.sees(name := ".".join(full[:k])):
                    return self.index.alias.get(name, name), k + 1
            return None
        around, opened = self.places(space, opens)
        if extra:
            around = tuple(self.around(extra)) + around
        parts = name.split(".")
        for p in around:
            for k in range(len(parts), 0, -1):
                full = p + "." + ".".join(parts[:k])
                if self.sees(full):
                    return self.index.alias.get(full, full), k
        for k in range(len(parts), 0, -1):
            short = ".".join(parts[:k])
            if self.sees(short):
                return self.index.alias.get(short, short), k
            for p in reversed(opened):
                if self.sees(full := f"{p}.{short}"):
                    return self.index.alias.get(full, full), k
            if k == 1:
                for o, some in self.some:
                    if short in some and (p := self.space(o, space, opens)) and self.sees(f"{p}.{short}"):
                        return f"{p}.{short}", 1
        return None

    # ------------------------------------------------------------ names bound in a declaration
    def bound(self, i: int) -> dict[str, str]:
        """The names bound in declaration number `i`, with the head of the written type (or ''); `self.since[i]`
        has where each is first bound: before that, the name is something else."""
        if i not in self.locals:
            d = self.source.declarations[i]
            begin = d.at + len(d.short)
            code = self.source.code[begin:d.end]
            out: dict[str, str] = dict(self.file_bound)
            since = self.since[i] = {}
            scopes = self.scopes[i] = {}
            lasting: set[str] = set(self.file_bound)

            def put(w: str, at: int, kind: str = "", end: int = 0) -> None:
                if end:
                    scopes.setdefault(w, []).append((begin + at, begin + end))
                else:
                    lasting.add(w)
                if not out.get(w):
                    out[w] = kind
                if w not in self.file_bound:
                    since[w] = min(since.get(w, begin + at), begin + at)
            for m in BINDER_GROUP.finditer(code):
                for w in m.group(1).split():
                    put(w, m.start(), m.group(2) or "")
            if d.kind in ("structure", "class"):   # its fields
                for m in STRUCTURE_FIELDS.finditer(code):
                    for w in m.group(1).split():
                        put(w, m.start())
            for m in GENERALIZE.finditer(code):
                for w in IDENT.findall(m.group(1)):
                    put(w, m.start())
            for m in BOUND.finditer(code):
                e = STOP.search(code, m.end())
                while e and e.group() == "," and code.count("⟨", m.end(), e.start()) > code.count("⟩", m.end(), e.start()):
                    e = STOP.search(code, e.end())   # inside a pattern
                part = code[m.end():e.start() if e else len(code)]
                if m.group() in ("show", "from", "if", "match", "classical"):
                    continue
                if m.group() in ("rcases", "cases", "induction") and not (e and e.group() == ":"):
                    continue   # a term; the names come after `with`
                if m.group() in ("funext", "ext") and part.lstrip()[:1] in ("(", "⟨", ""):
                    continue   # the theorem
                if m.group() in ("have", "haveI", "let", "letI", "set", "suffices"):
                    part = part if "⟨" in part else part.strip().split(" ")[0]
                end = scope_end(code, m.start()) if m.group()[0] in "f∀∃λ∑∏∫" and m.group() not in ("funext", "filter_upwards", "from") else 0
                for w in IDENT.findall(part):
                    if "." not in w:
                        put(w, m.start(), "", end)
                if m.group() in ("have", "haveI", "let", "letI") and e and e.group() == ":":
                    t = IDENT.match(code, e.end() + (len(code[e.end():]) - len(code[e.end():].lstrip())))
                    w = IDENT.findall(part)
                    if t and len(w) == 1 and not out.get(w[0]):
                        out[w[0]] = t.group()
            for w in lasting:
                scopes.pop(w, None)
            self.locals[i] = out
        return self.locals[i]

    def binds(self, i: int, word: str, at: int) -> bool:
        """Is `word`, bound somewhere in declaration number `i`, bound at `at`?"""
        if self.since[i].get(word, 0) > at:
            return False
        scopes = self.scopes[i].get(word)
        return not scopes or any(a <= at < b for a, b in scopes)

    def type_end(self, i: int) -> int:
        """Where the type of declaration number `i` ends.  An inductive type is known inside itself."""
        if i not in self.typed:
            d = self.source.declarations[i]
            self.typed[i] = d.at if "inductive" in d.kind or d.kind in ("structure", "class") else signature_end(self.source, d)
        return self.typed[i]

    # ------------------------------------------------------------ fields
    def member(self, head_type: str, field: str, pos: int) -> str | None:
        """The declaration `T.field`, if `head_type` as written at `pos` means `T`."""
        t = self.declaration(head_type, pos) if head_type else None
        return f"{t[0]}.{field}" if t and f"{t[0]}.{field}" in self.index.names else None

    # ------------------------------------------------------------ every name of the file
    def uses(self):
        """(start, end, declaration or None, name of the field or None) of each name in the file that
        is a declaration of the checkout, or the field of something.  For a field whose type is not
        known, the declaration is None."""
        code, ds = self.source.code, self.source.declarations
        for m in USE.finditer(code):
            text, at = m.group(), m.start()
            i = bisect.bisect_right(self.starts, at) - 1
            inside = i >= 0 and at < ds[i].end
            if i >= 0 and ds[i].at == at or text == "at":
                continue
            if text in TACTICS and BEFORE_TACTIC.search(code, max(0, code.rfind("\n", 0, at) + 1), at) and (
                    AFTER_ALONE.match(code, m.end()) if text in ("left", "right") else code[at - 1] != "("):
                continue
            if text.startswith("."):
                # `.foo`, `(…).foo`, or a constructor of the expected type
                yield from self.chain(text, at, "", at)
                continue
            if (text in self.index.fields and FIELD_GIVEN.match(code, m.end())
                    and FIELD_BEFORE.search(code[max(0, at - 80):at])):
                continue
            parts = text.split(".")
            bound = self.bound(i) if inside else self.file_bound
            if parts[0] in bound and (not inside or self.binds(i, parts[0], at)):
                if len(parts) > 1:
                    yield from self.chain(text[len(parts[0]):], at + len(parts[0]), bound[parts[0]], at)
                continue
            q = self.declaration(text, at, ds[i].name.rpartition(".")[0] if inside else "",
                                 ds[i].name if inside and at < self.type_end(i) else "")
            if q:
                k = len(".".join(parts[: q[1]]))
                yield at, at + k, q[0], None
                if k < len(text):
                    yield from self.chain(text[k:], at + k, "=" + self.index.types.get(q[0], ""), at)
            elif len(parts) > 1 and not re.match(r"[A-Z][A-Za-z]", parts[0]) and parts[0] not in self.index.spaces:
                # a variable of a pattern: `| .not a => a.foo`
                yield from self.chain(text[len(parts[0]):], at + len(parts[0]), "", at)
            else:
                yield at, at + len(text), None, None

    def chain(self, text: str, at: int, head_type: str, pos: int):
        """The fields `.a.b` after something of type `head_type` (after `=`: as written elsewhere)."""
        for m in FIELDS.finditer(text):
            f = m.group(1)
            full = None
            if head_type.startswith("="):
                full = next((n for n in self.index.children.get(f, ())
                             if head_type[1:] and n.rpartition(".")[0].endswith(head_type[1:].split(".")[-1])
                             and n.split(".")[-2] == head_type[1:].split(".")[-1]), None)
            elif head_type:
                full = self.member(head_type, f, pos)
            yield at + m.start(1), at + m.end(1), full, f
            head_type = "=" + self.index.types.get(full, "") if full else ""
