"""Paths, release identifiers and limits for rule generation."""

from __future__ import annotations

import pathlib

ROOT = pathlib.Path(__file__).resolve().parents[2]


RELEASE = "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
GENERATOR = "scripts/state_rubi_rules.py"
# The statement families of OSRExport/Discovery.lean, as theorem name infixes.
LAYOUT = ROOT / "data" / "layout-v2.tsv"
NOT_MIGRATED = ROOT / "data" / "not-migrated.tsv"
PRIORITY_BASE = 200000
MAX_CLAUSES = 16  # a longer normal form is reduced first (`reduced`)
MAX_REDUCED = 48


class Unsupported(Exception):
    """The rule cannot be stated: `what` names the missing symbol or construct."""

    def __init__(self, what: str, detail: str = ""):
        super().__init__(what)
        self.what = what
        self.detail = detail
