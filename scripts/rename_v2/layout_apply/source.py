"""Old Lean source, declaration positions, and scoped context."""

from __future__ import annotations

import difflib
import re
import subprocess
from pathlib import Path
from dataclasses import dataclass, field

ROOT = Path(__file__).resolve().parents[3]
ILEAN = ROOT / ".lake" / "ilean-cd398a4"

CATALOGUE_NAME = re.compile(
    r"\.(entries\w*|catalogPart\w*|catalog\w*|integrationEntries\w*|fractionalRecords\w*|"
    r"records\w*|\w*_wellFormed|unsupported\w*|stated\w*Entries\w*)$")

PREFIX_LINE = re.compile(r"^\s*(set_option\s+\S+\s+\S+\s+in|open\s+[^\n]*\s+in|omit\s+[^\n]*\s+in|"
                         r"include\s+[^\n]*\s+in|"
                         r"attribute\s+\[[^\]]*\]\s+[^\n]*\s+in|@\[[^\]]*\])\s*$")


# ---------------------------------------------------------------- source positions

def utf16_to_index(line: str, col16: int) -> int:
    """The code point index of a UTF-16 column (Lean's LSP positions)."""
    n = 0
    for i, ch in enumerate(line):
        if n >= col16:
            return i
        n += 2 if ord(ch) > 0xFFFF else 1
    return len(line)


@dataclass
class Source:
    module: str
    path: Path
    lines: list[str]

    def offset(self, line: int, col16: int) -> int:
        """Character offset of a (0-based line, UTF-16 column) position."""
        base = sum(len(l) + 1 for l in self.lines[:line])
        return base + utf16_to_index(self.lines[line], col16) if line < len(self.lines) else base

    @property
    def text(self) -> str:
        return "\n".join(self.lines)


def module_path(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


# ---------------------------------------------------------------- context of a position

SCOPE_OPEN = re.compile(r"^(namespace|section|noncomputable\s+section|@\[expose\]\s+public\s+section|"
                        r"public\s+section)\b\s*([\w.]*)")
SCOPE_END = re.compile(r"^end\b")
CONTEXT_LINE = re.compile(r"^(open\s|variable\s|variable$|set_option\s|local\s+(macro|syntax|notation|"
                          r"infix|elab|instance|attribute)|macro_rules|local\s+macro_rules|"
                          r"attribute\s+\[local)")


def context_at(src: Source, line: int) -> list[str]:
    """The top-level `open`, `variable`, `set_option` and local macro commands in effect at a
    line, with their continuation lines, in order (scopes closed before it are dropped)."""
    scopes: list[list[str]] = [[]]
    i = 0
    while i < min(line, len(src.lines)):
        l = src.lines[i]
        if SCOPE_OPEN.match(l) and not l.rstrip().endswith(" in"):
            scopes.append([])
            i += 1
            continue
        if SCOPE_END.match(l):
            if len(scopes) > 1:
                scopes.pop()
            i += 1
            continue
        if CONTEXT_LINE.match(l) and not re.search(r"\sin\s*$", l):
            block = [l]
            j = i + 1
            while j < len(src.lines) and (src.lines[j].startswith((" ", "\t", "|")) and
                                          src.lines[j].strip()):
                block.append(src.lines[j])
                j += 1
            scopes[-1].append("\n".join(block))
            i = j
            continue
        i += 1
    return [c for s in scopes for c in s]


# ---------------------------------------------------------------- text of declarations

ILEAN_COMMIT = "cd398a4"
# The Mathlib a proof module sees.  Before the narrowing every module saw all of Mathlib through
# OSR.Registry; proofs and lemmas now import this list (scripts/rename_v2/mathlib-imports.txt).
MATHLIB_MODULE = "OSR.Toolkit.MathlibImports"
_changed_since = None


def changed_since() -> set[str]:
    global _changed_since
    if _changed_since is None:
        out = subprocess.run(["git", "diff", "--name-only", ILEAN_COMMIT, "--", "OSR", "OSRTest"],
                             cwd=ROOT, capture_output=True, text=True, check=True).stdout
        _changed_since = set(out.split())
    return _changed_since


class Src:
    """A source file.  Positions in the .ilean files are positions in the file as it was at
    `ILEAN_COMMIT`; a file changed since is read now and positions are carried over line by
    line (unchanged lines keep their text)."""

    def __init__(self, module: str):
        self.module = module
        self.path = module_path(module)
        self.text = self.path.read_text()
        self.lines = self.text.split("\n")
        self.starts = [0]
        for l in self.lines:
            self.starts.append(self.starts[-1] + len(l) + 1)
        self.line_map = None
        rel_path = str(self.path.relative_to(ROOT))
        if rel_path in changed_since():
            try:
                old = subprocess.run(["git", "show", f"{ILEAN_COMMIT}:{rel_path}"], cwd=ROOT,
                                     capture_output=True, text=True, check=True).stdout
            except subprocess.CalledProcessError:
                old = None
            if old is not None and old != self.text:
                sm = difflib.SequenceMatcher(None, old.split("\n"), self.lines, autojunk=False)
                m = {}
                for a, b, n in sm.get_matching_blocks():
                    for k in range(n):
                        m[a + k] = b + k
                self.line_map = m

    def map_line(self, line: int) -> int:
        if self.line_map is None:
            return line
        if line in self.line_map:
            return self.line_map[line]
        k = line
        while k > 0 and k not in self.line_map:
            k -= 1
        return self.line_map.get(k, 0) + (line - k)

    def off(self, line: int, col16: int) -> int:
        if line >= len(self.lines):
            return len(self.text)
        return self.starts[line] + utf16_to_index(self.lines[line], col16)

    def slice(self, r) -> str:
        return self.text[self.off(r[0], r[1]):self.off(r[2], r[3])]


def decl_text(src: Src, d) -> str:
    if d.range is None:
        fill_range(src, d)
    return src.slice(d.range)


COMMAND_START = re.compile(r"^(?:@\[|/--|(?:private|protected|noncomputable|partial|unsafe|"
                           r"nonrec|public|meta)\s|theorem|lemma|def|abbrev|instance|structure|"
                           r"inductive|class|example|opaque|axiom)")


def fill_range(src: Src, d):
    """The range of a declaration the .ilean gives only a name position for: back to the line
    its command starts on, on to the line before the next top-level command."""
    line = d.selection[0]
    while line > 0 and not COMMAND_START.match(src.lines[line]):
        line -= 1
    end = d.selection[0] + 1
    while end < len(src.lines):
        l = src.lines[end]
        if l and not l[0].isspace() and not l.startswith((")", "]", "}", "|", "--")):
            break
        end += 1
    while end - 1 > d.selection[0] and not src.lines[end - 1].strip():
        end -= 1
    d.range = (line, 0, end - 1, len(src.lines[end - 1]))


def decl_extent(src: Src, d) -> tuple[int, int]:
    """Character extent of a declaration with its prefix lines (`set_option … in`,
    attributes, a doc comment above the range)."""
    if d.range is None:
        fill_range(src, d)
    start = src.off(d.range[0], 0)
    line = d.range[0]
    while line > 0:
        prev = src.lines[line - 1]
        if PREFIX_LINE.match(prev):
            line -= 1
            continue
        if prev.rstrip().endswith("-/"):
            j = line - 1
            while j >= 0 and "/--" not in src.lines[j] and "/-!" not in src.lines[j]:
                j -= 1
            if j >= 0 and "/--" in src.lines[j]:
                line = j
                continue
        break
    start = src.off(line, 0)
    end = src.off(d.range[2], d.range[3])
    return start, end


# ---------------------------------------------------------------- scopes

def scope_at(src: Src, line: int) -> str:
    """The namespace in effect at a line."""
    stack: list[tuple[str, str]] = []
    for l in src.lines[:line]:
        m = re.match(r"^namespace\s+([\w.]+)", l)
        if m:
            stack.append(("ns", m.group(1)))
            continue
        if re.match(r"^(noncomputable\s+)?section\b|^@\[expose\]\s+public\s+section|^public\s+section", l):
            stack.append(("sec", ""))
            continue
        if re.match(r"^end\b", l) and stack:
            stack.pop()
    return ".".join(n for k, n in stack if k == "ns")


def rel(full: str, ns: str) -> str:
    """The shortest way to write `full` inside namespace `ns` by namespace nesting."""
    parts = ns.split(".") if ns else []
    for i in range(len(parts), 0, -1):
        p = ".".join(parts[:i])
        if full.startswith(p + "."):
            rest = full[len(p) + 1:]
            # a name whose first component is itself a namespace inside ns is ambiguous
            return rest
    return full


def resolved_by_nesting(text: str, full: str, ns: str) -> bool:
    parts = ns.split(".") if ns else []
    for i in range(len(parts), -1, -1):
        p = ".".join(parts[:i])
        if (p + "." + text if p else text) == full:
            return True
    return False


SYNTAX_DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(local\s+|scoped\s+)?(syntax|macro_rules|macro|"
                         r"notation|infixl?|infixr|prefix|postfix|elab|elab_rules|declare_syntax_cat)\b")
