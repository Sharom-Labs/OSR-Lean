"""Read the table of condition ranges and the real-domain results."""

from __future__ import annotations

import collections
import pathlib

from .config import ROOT

REAL_EMPTY = {row[0]: row[2] for row in (
    line.split("\t") for line in
    (ROOT / "data" / "no-instance.tsv").read_text(encoding="utf-8").splitlines()
    if line and not line.startswith("#")) if row[1] == "real"}
MARKER = "\u0001"
NO_SAMPLE = "sufficient, no sample outside"
RANGES_PATH = ROOT / "data" / "condition-ranges.tsv"


def load_ranges(path: pathlib.Path = RANGES_PATH) -> dict[str, list[tuple[str, ...]]]:
    """data/condition-ranges.tsv: rule id -> its rows (test, stated, real, complex, reason)."""
    out = collections.defaultdict(list)
    for line in path.read_text(encoding="utf-8").splitlines():
        if line and not line.startswith("#"):
            i, *cells = line.split("\t")
            if len(cells) != 5:
                raise ValueError(f"{path.name}: {i} has {len(cells) + 1} columns, not 6")
            out[i].append(tuple(cells))
    return dict(out)


RANGES = load_ranges()
