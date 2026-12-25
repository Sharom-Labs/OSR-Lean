"""Read Lean files without Lean: declarations with their full names, the namespaces and `open`s
in effect at a position, and the identifiers of a file outside comments and strings.

Enough for names, and nothing more: it knows `namespace`, `section`, `mutual`, `end`, `open`,
`variable`, and the declaration keywords.  `scripts/names/rename.py --ilean` compares its answers
with those of a build.
"""
from __future__ import annotations

import bisect
import re
from dataclasses import dataclass, field
from pathlib import Path

WORD = r"[^\W\d][\w'!?₀-₉]*|«[^»]*»"
IDENT = re.compile(rf"(?<![\w.'!?»])(?:{WORD})(?:\.(?:{WORD}))*")
MODIFIERS = r"(?:(?:private|protected|public|noncomputable|nonrec|partial|unsafe|scoped|local|meta)\s+)*"
DECL = re.compile(rf"^[ \t]*(?:@\[[^\]]*\]\s*)*({MODIFIERS})(theorem|lemma|def|abbrev|instance|structure|class inductive|class|"
                  rf"inductive|opaque|axiom)\s+((?:{WORD})(?:\.(?:{WORD}))*)", re.M)
SCOPE = re.compile(rf"^[ \t]*(?:(?:@\[expose\]|public|noncomputable|meta)[ \t]+)*(namespace|section|mutual|end)\b(?:[ \t]+((?:{WORD})(?:\.(?:{WORD}))*))?", re.M)
OPEN = re.compile(r"^[ \t]*open[ \t]+(?!private)(?:scoped[ \t]+)?([^\n(]*?)(?:[ \t]+(in|hiding|renaming)\b.*|[ \t]*(\([^)]*\)).*)?$", re.M)


INTERPOLATED = re.compile(r"(?:\b[smf]!|\b(?:throw|log)(?:Error|Info|Warning)(?:At [\w.]+)?\s+)$")


def interpolated(text: str, s: int) -> tuple[int, str]:
    """The end of the interpolated string at `s`, and it with only the code in its braces left."""
    out, e = [" "], s + 1
    while e < len(text) and text[e] != '"':
        if text[e] == "{":
            depth, a = 1, e + 1
            e = a
            while e < len(text) and depth:
                if text[e] == '"':      # a string in the code
                    e = interpolated(text, e)[0] if INTERPOLATED.search(text, max(0, e - 80), e) else \
                        re.compile(r'"(?:\\.|[^"\\])*"?', re.S).match(text, e).end()
                    continue
                depth += {"{": 1, "}": -1}.get(text[e], 0)
                e += 1
            out.append(" " + blank(text[a:e - 1]) + " ")
        else:
            n = 2 if text[e] == "\\" else 1
            out.append(re.sub(r"[^\n]", " ", text[e:e + n]))
            e += n
    return e + 1, "".join(out) + " "


def blank(text: str) -> str:
    """The text with comments and strings replaced by spaces, positions kept; the code in the braces of an
    interpolated string stays."""
    out = []
    i = last = 0
    token = re.compile(r'/-|--|"|\'(?:\\.|[^\\\'])\'')
    while True:
        m = token.search(text, i)
        if not m:
            break
        s = m.start()
        if m.group() == "/-":
            depth, e = 1, s + 2
            step = re.compile(r"/-|-/")
            while depth:
                n = step.search(text, e)
                if not n:
                    e = len(text)
                    break
                depth += 1 if n.group() == "/-" else -1
                e = n.end()
        elif m.group() == "--":
            e = text.find("\n", s)
            e = len(text) if e < 0 else e
        elif m.group() == '"' and INTERPOLATED.search(text, max(0, s - 80), s):
            e, kept = interpolated(text, s)
            out += [text[last:s], kept]
            i = last = e
            continue
        elif m.group() == '"':
            e = s + 1
            while e < len(text) and text[e] != '"':
                e += 2 if text[e] == "\\" else 1
            e += 1
        else:
            i = m.end()
            continue
        out.append(text[last:s])
        out.append(re.sub(r"[^\n]", " ", text[s:e]))
        i = last = e
    out.append(text[last:])
    return "".join(out)


@dataclass
class Declaration:
    name: str          # full name
    short: str         # the name as written
    kind: str
    private: bool
    start: int         # position of the modifiers or keyword
    at: int            # position of the name
    end: int = 0       # where the next declaration or command starts


@dataclass
class Source:
    text: str
    code: str = ""
    declarations: list[Declaration] = field(default_factory=list)
    scopes: list[tuple[int, str, tuple[str, ...]]] = field(default_factory=list)
    opens_in: list[tuple[int, int, tuple[str, ...]]] = field(default_factory=list)

    def __post_init__(self) -> None:
        self.code = blank(self.text)
        code = self.code
        events = [(m.start(), "scope", m) for m in SCOPE.finditer(code)]
        events += [(m.start(), "decl", m) for m in DECL.finditer(code)]
        events += [(m.start(), "open", m) for m in OPEN.finditer(code)]
        events.sort(key=lambda e: e[0])
        stack: list[tuple[str, str, int]] = []   # (kind, name, number of opens before)
        opens: list[str] = []
        starts = [e[0] for e in events] + [len(code)]

        def note(pos: int) -> None:
            self.scopes.append((pos, ".".join(n for k, n, _ in stack if k == "namespace"), tuple(opens)))

        note(0)
        for i, (pos, what, m) in enumerate(events):
            if what == "scope":
                kind, name = m.group(1), m.group(2) or ""
                if kind == "end":
                    if name and stack:
                        # `end A.B` closes one `namespace A.B` or `namespace A` and `namespace B`
                        left = name
                        while stack and left:
                            k, n, o = stack.pop()
                            del opens[o:]
                            if n == left:
                                break
                            left = left[: -len(n) - 1] if n and left.endswith("." + n) else left
                            if not n:
                                continue
                    elif stack:
                        _, _, o = stack.pop()
                        del opens[o:]
                else:
                    if kind == "section" and pos < 4000 and "public section" in m.group(0):
                        continue
                    stack.append((kind, name, len(opens)))
                note(m.end())
            elif what == "open":
                names = tuple(m.group(1).split())
                if m.group(2) == "in":
                    nxt = next((s for s in starts[i + 1:] if s > m.end()), len(code))
                    after = [s for s in starts[i + 1:] if s > nxt]
                    self.opens_in.append((m.end(), after[0] if after else len(code), names))
                elif not m.group(3):
                    opens.extend(names)
                    note(m.end())
            else:
                space = ".".join(n for k, n, _ in stack if k == "namespace")
                short = m.group(3)
                full = short[7:] if short.startswith("_root_.") else (space + "." if space else "") + short
                self.declarations.append(Declaration(full, short, m.group(2), "private" in m.group(1),
                                                     m.start(), m.start(3), starts[i + 1]))
        self._pos = [s[0] for s in self.scopes]

    def context(self, pos: int) -> tuple[str, tuple[str, ...]]:
        """The namespace and the opened namespaces at a position."""
        _, space, opens = self.scopes[bisect.bisect_right(self._pos, pos) - 1]
        for a, b, names in self.opens_in:
            if a <= pos < b:
                opens = opens + names
        return space, opens


def signature(source: Source, d: Declaration) -> str:
    """The binders and the type of a declaration."""
    return source.text[d.at + len(d.short):signature_end(source, d)].strip()


def signature_end(source: Source, d: Declaration) -> int:
    """Where the binders and the type of a declaration end: at the `:=`, `where`, or `|` outside brackets."""
    code = source.code
    depth, i = 0, d.at + len(d.short)
    while i < d.end:
        c = code[i]
        if c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth -= 1
        elif depth == 0:
            if code.startswith(":=", i) or (c == "|" and code[code.rfind("\n", 0, i) + 1:i].strip() == ""):
                break
            if code.startswith("where", i) and not (code[i - 1].isalnum() or code[i + 5:i + 6].isalnum()):
                break
        i += 1
    return i


def conclusion(sig: str) -> tuple[str, str]:
    """(binders, conclusion) of a signature: split at the first `:` outside brackets."""
    depth = 0
    for i, c in enumerate(sig):
        if c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth -= 1
        elif c == ":" and depth == 0:
            return sig[:i].strip(), sig[i + 1:].strip()
    return sig.strip(), ""


def lean_files(root: Path) -> list[Path]:
    out = []
    for top in ("OSR", "OSRTest", "OSRExport", "OSRText", "CoreV2Proto", "scripts"):
        if (root / top).is_dir():
            out += sorted((root / top).rglob("*.lean"))
    return [p for p in out if p.parent != root / "scripts/names"] + sorted(p for p in root.glob("*.lean"))
