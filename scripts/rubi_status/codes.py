"""Status codes, rule locations and links used throughout the dashboard."""

from __future__ import annotations

import pathlib
import re

REPO_URL = "https://github.com/Sharom-Labs/OSR-Lean"
SITE_URL = "https://sharom-labs.github.io/OSR-Lean/"
CLAIM_URL = "https://github.com/Sharom-Labs/OSR-Lean/issues/new?template=claim-unit.yml"
CONTRIBUTING_URL = REPO_URL + "/blob/main/CONTRIBUTING.md"
ROOT = pathlib.Path(__file__).resolve().parents[2]

# Status codes used in data.json, best first within a domain.
# A v1 proof reads powers only at integer exponents. "p"/"pv" need a proof
# that covers every exponent: a v1 record whose exponents are all integers
# (`exponent_class`), or a proof under the non-integer power extension
# (`integration.<name>.json` beside the v1 files). Other v1 proofs give
# "i"/"iv", proved for integer exponents only. "pd" is a proof over ℝ of a rule that leaves out a
# branch cut (`CalculusRule.offCutReal`) that is an interval there, so the rule covers a part of the line.
# "cu", "re", and "no" are decided from the statement and from RUBI's rule (scripts/statement_content.py):
# "cu" is a proof with a constant where RUBI has any function of x, "re" a proof that says only that the
# integral equals itself, and "no" a rule of RUBI that returns the integral as it is. "ex" is a proof for
# every expansion of the integrand that is right, which leaves RUBI's own expansion to be checked.
LABELS = {
    "p": "fully proved",
    "pv": "fully proved, mapping provisional",
    "i": "proved for integer exponents only",
    "iv": "proved for integer exponents only, mapping provisional",
    "pd": "proved on part of the domain",
    "cu": "proved for constant u only",
    "ex": "holds if the expansion is right",
    "re": "only restates the integral",
    "u": "unproved",
    "x": "unsupported",
    "no": "Rubi gives no answer",
    "na": "not applicable",
    "r": "refuted",
    "b": "refuted, but may hold at ordinary points",
    "nm": "non-integer powers, not yet stated",
    "ns": "not started",
}
RANK = {"p": 7, "pv": 6, "i": 5, "iv": 4, "pd": 3.5, "cu": 3.3, "ex": 3.2, "re": 3.1, "u": 3, "x": 2, "na": 1.8, "no": 1.7, "b": 1.5, "r": 1}
ORDER = ["p", "pv", "i", "iv", "pd", "cu", "ex", "re", "r", "b", "u", "x", "no", "na", "nm", "ns"]
PROOF = {"p", "pv", "i", "iv", "pd"}
INTEGER_ONLY = {"p": "i", "pv": "iv"}
KINDS = {"r": "4.17.3.0", "o": "4.16.1", "l": "list"}
DOMAINS = {"real": "R", "complex": "C"}
SYMBOL = {"R": "ℝ", "C": "ℂ"}

LEGACY = re.compile(r"rubi(@[0-9a-f]+)?:(.*?)(?:\.m)?:(\d+)$")


def fmt(n: int) -> str:
    return f"{n:,}"


def parse_legacy(legacy: str | None):
    """Return (section path, rule number, from the release) or None."""
    m = LEGACY.match(legacy or "")
    if not m:
        return None
    return m.group(2), int(m.group(3)), m.group(1) is not None


def section_key(path: str):
    """Sort key: chapter, numeric section number, then title."""
    last = path.rsplit("/", 1)[-1]
    num, _, title = last.partition(" ")
    return tuple(int(x) for x in num.split(".") if x.isdigit()), title


def split_section(path: str):
    last = path.rsplit("/", 1)[-1]
    num, _, title = last.partition(" ")
    return num, title


def chapter_of(path: str):
    head = path.split("/", 1)[0]
    num, _, title = head.partition(" ")
    return int(num), title
