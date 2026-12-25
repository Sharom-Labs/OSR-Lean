"""The names of rules and of their proofs (CONTRIBUTING.md, "Names").

A rule has one name: `OSR.Rubi.<name>` in Lean, `integration.<name>` in the export.
"""
from __future__ import annotations

import re

DOMAINS = ("real", "complex")
RULE = re.compile(r"(?:integration\.|OSR\.Rubi\.)?rubi(\d+[A-Z]?(?:_\d+[A-Z]?)*)(Unreleased|Version4_16)?Rule(\d{3})")


def section(number: str) -> str:
    """`1.1.1.2` -> `01_01_01_02`."""
    return "_".join(f"{int(p):02}" if p.isdigit() else p.upper() for p in number.split("."))


def section_module(number: str, old: bool = False) -> str:
    """The folder and namespace of a section; `old`: a section of Rubi 4.16.1 whose number the release uses again."""
    return "Section" + re.sub(r"_(?=[A-Z])", "", section(number)) + ("Version4_16" if old else "")


def rule_name(number: str, n: int, released: bool = True) -> str:
    """The start of a rule's name.  The person who adds the rule appends what its integrand is and what the rule does."""
    return "rubi" + re.sub(r"_(?=[A-Z])", "", section(number)) + ("" if released else "Version4_16") + f"Rule{n:03}"


def rule_number(name: str) -> str:
    """The start of a name, up to the rule's number: the same for a rule and its variants."""
    m = RULE.match(name)
    return m[0] if m else name


def variant_of(name: str, names) -> str | None:
    """The rule that `name` is a variant of: the longest other one of `names` that `name` starts with, and
    continues with a new word (`...ClosedForm` for `...ClosedFormNondegenerate`)."""
    for k in range(len(name) - 1, 0, -1):
        if name[k].isupper() and name[:k] in names:
            return name[:k]
    return None


def proof_name(rule: str, domain: str, all_exponents: bool = True, refuted: bool = False, with_heads: bool = False) -> str:
    return (f"{rule}_{'not_' if refuted else ''}holds_{domain}{'_with_heads' if with_heads else ''}"
            f"{'' if all_exponents else '_integer_exponents'}")


def proof_names(rule: str) -> list[str]:
    """All names that a proof or a counterexample can have."""
    return [proof_name(rule, d, e, r, h) for r in (False, True) for h in (False, True) for e in (False, True)
            for d in DOMAINS]


def layout_names(rule: str) -> list[str]:
    """The names that a layout row lists: those that a rule with one statement uses."""
    return [n for n in proof_names(rule) if "_with_heads" not in n]


def is_over(theorem: str, domain: str) -> bool:
    """Whether the name is that of a proof or a counterexample over this domain."""
    return bool(re.search(rf"_holds_{domain}(?:_with_heads)?(?:_integer_exponents)?$", theorem))


def is_for_all_exponents(theorem: str) -> bool:
    return bool(re.search(r"_holds_(?:real|complex)(?:_with_heads)?$", theorem))


def is_refutation(theorem: str) -> bool:
    return "_not_holds_" in theorem
