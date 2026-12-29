"""Reproduce the declarations and local context of a planned part."""

from __future__ import annotations

import re
from dataclasses import dataclass, field

from .source import SCOPE, File, Item, Stop, unused_macros

@dataclass
class Part:
    name: str
    places: set[int]
    keys: list = field(default_factory=list)
    about: str = ""            # of a file of shared helpers
    imports: list[str] = field(default_factory=list)  # other parts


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
