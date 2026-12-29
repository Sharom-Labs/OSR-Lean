"""Read and write data/rule-notes.tsv, the notes (findings) of the Integration rules.

A note says how the statement was made: how a Rubi construct is read, which test is read as
satisfied, what a variant adds.  The exporter puts a rule's notes before the docstrings of its
counterexamples in the rule's `findings`.  Tab-separated: `#` lines are comments; a line
`=<key><TAB><text>` defines a text shared by several rules; any other line is a rule id and its
notes in order, each `=<key>` or the text itself.
"""
from __future__ import annotations

import collections
import hashlib
from pathlib import Path

PATH = Path(__file__).resolve().parent.parent / "data" / "rule-notes.tsv"
HEADER = ("# Notes (findings) of the Integration rules; format in scripts/rule_notes.py. "
          "Read by scripts/Export.lean.\n")


def split_table(path: Path) -> tuple[dict[str, str], dict[str, list[str]]]:
    """Collect definitions and rule cells before resolving any reference."""
    shared, notes = {}, {}
    for n, line in enumerate(path.read_text(encoding="utf-8").split("\n"), 1):
        if not line or line.startswith("#"):
            continue
        head, *cells = line.split("\t")
        if head.startswith("="):
            if len(cells) != 1:
                raise ValueError(f"{path}:{n}: shared text {head} needs two columns")
            text, = cells
            if head in shared and shared[head] != text:
                raise ValueError(f"{path}:{n}: {head} defines two different notes")
            shared[head] = text
        else:
            if head in notes:
                raise ValueError(f"{path}:{n}: rule {head} is listed twice")
            notes[head] = cells
    return shared, notes


def read(path: Path = PATH) -> dict[str, list[str]]:
    shared, notes = split_table(path)
    for rule, cells in notes.items():
        for i, cell in enumerate(cells):
            if not cell.startswith("="):
                continue
            if cell not in shared:
                raise ValueError(f"{path}: rule {rule} uses undefined text {cell}")
            cells[i] = shared[cell]
    return notes


def shared_key(text: str, used: dict[str, str]) -> str:
    """Choose a content key, lengthening it if it already names another text."""
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    for n in range(10, len(digest) + 1):
        key = "=" + digest[:n]
        if key not in used or used[key] == text:
            return key
    raise ValueError(f"every content key is occupied for note {text!r}")


def merge_keys(ours: dict[str, str], theirs: dict[str, str]) -> dict[str, str]:
    """Keep our existing keys; add theirs without assigning two texts to a key."""
    out = dict(ours)
    used = {k: t for t, k in ours.items()}
    for text, key in theirs.items():
        if text not in out:
            if key in used:
                key = shared_key(text, used)
            out[text] = key
            used[key] = text
    return out


def render(notes: dict[str, list[str]], old: dict[str, str] | None = None) -> str:
    """Keep keys already in use; give repeated new texts content keys."""
    old = dict(old or {})
    used = {k: t for t, k in old.items()}
    if len(used) != len(old):
        raise ValueError("a shared key defines two different notes")
    count = collections.Counter(t for ts in notes.values() for t in ts)
    for text in sorted(count):
        if any(c in text for c in "\t\r\n") or text.startswith("="):
            raise ValueError(f"not a note: {text!r}")
        if count[text] > 1 and text not in old:
            key = shared_key(text, used)
            old[text] = key
            used[key] = text
    lines = [HEADER]
    # Preserve the order of the historical numeric definitions. Hex keys can
    # consist only of digits too; length is not part of the reader contract.
    lines += [f"{key}\t{text}\n" for text, key in old.items()]
    lines += ["\t".join([i] + [old.get(t, t) for t in ts]) + "\n" for i, ts in notes.items()]
    return "".join(lines)


def keys(path: Path = PATH) -> dict[str, str]:
    shared, _ = split_table(path)
    return {text: key for key, text in shared.items()}


def write(notes: dict[str, list[str]], path: Path = PATH) -> None:
    path.write_text(render(notes, keys(path) if path.exists() else None), encoding="utf-8")
