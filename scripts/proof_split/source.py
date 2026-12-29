"""Read Lean declarations, scopes, macros and their references."""

from __future__ import annotations

import re
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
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
