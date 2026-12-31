"""Profiles for ordinary translated Rubi rule records.

Families own any special mappings from written forms to Lean statements.
The checker owns reading, equality, ledger coverage and domain checks.
"""
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

from rubi_extension_conditional import ConditionalForm


@dataclass(frozen=True)
class TypedRecord:
    namespace: str
    theorem: str
    signature: str
    rule: str
    heads: str


@dataclass(frozen=True)
class RecordForm:
    pattern_domain: bool = True
    constructor_fields: bool = False
    applied: bool = False
    holds: str | None = None
    conditional: Callable[[object], ConditionalForm | None] = lambda rule: None
    typed: Callable[[Path, object, dict, str], TypedRecord | None] | None = None
    complex_cuts: Callable[[object, object], tuple] = lambda rule, result: ()
    shared_heads: Callable[[object, str, str, set], set] = lambda rule, domain, heads, wanted: wanted


DEFAULT = RecordForm()
ANGLES = RecordForm(pattern_domain=False)
