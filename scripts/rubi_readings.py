"""Further readings of RUBI's tests and programs, for the rules the other readings leave unstated.

`scripts/state_rubi_rules.py` calls `apply` last, after `scripts/rubi_shapes.py`.  A reading here
rewrites the parsed rule (pattern, conditions, result) into one the generator can state, and records
one finding, which says where it is more general than RUBI's rule (docs/fork-changes.md, "Further
readings").  A rule that needs its own text is in `scripts/rubi_restated.py`.
"""

from __future__ import annotations

from rubi_restated import RESTATED, term
from rubi_shapes import (DROPPED, DROPPED_NEGATIVE, Shapes, heads, infix, name, names, replace, rewrite,
                         times, walk)

from rubi_reading.conditions import ConditionReadings
from rubi_reading.context import (ANY_CONSTANTS, ANY_ROOT, CONSTANTS, EARLIER, EXPONENTS, HEADS,
                                  MEMBER_OF_X, NOT_FREE, PREDICATES, STRAY_FACTOR, TESTS, VALUES,
                                  _GCD, _LINES, _SIMPLIFY, ReadingTools, index_of, plain, sets)
from rubi_reading.functions import MovingFunctions
from rubi_reading.local_terms import LocalTerms
from rubi_reading.substitutions import SubstitutionReadings
from rubi_reading.tests import TestReadings


class Readings(LocalTerms, ConditionReadings, MovingFunctions, SubstitutionReadings, TestReadings, ReadingTools):
    def run(self) -> "Readings":
        first = (self.terms, self.unevaluated, self.guard_integral, self.member_of_x, self.constants, self.locals_first,
                 self.flatten, self.positive_index, self.weaker, self.earlier, self.integrals_of_sums, self.root_of_quotient,
                 self.symbolic_roots, self.unit_powers, self.written_twice, self.alternatives, self.missing_freeq,
                 self.stray_factor, self.misprint, self.two_forms, self.common_factor, self.rational_root, self.lowest_power,
                 self.divides, self.derivative_divides, self.bound_wildcards, self.polylog_argument,
                 self.constant_difference, self.named_functions, self.piecewise_linear, self.rational_functions,
                 self.derived_factor, self.linear_pairs, self.quotient_of_linears, self.generalized_remainder, self.integers,
                 self.denominators, self.other_variable, self.polynomial_functions, self.substituted_wildcards,
                 self.content, self.absolute, self.tests)
        for step in first:
            step()
        for step in (self.derivatives, self.linear_argument, self.function_of, self.polynomials,
                     self.subst_for_power, self.binomials, self.replace_all, self.drop, self.free_factors,
                     self.sums, self.helpers, self.derivative_in_result):
            step()
        return self


def key(legacy: str) -> str:
    """'1.4.1 #68' for a rule of the converted list, '1.1.1.1 #10*' for one of the pinned release."""
    release = legacy.startswith("rubi@")
    path, _, n = legacy.split(":", 1)[1].rpartition(":")
    section = path.split("/")[-1].removesuffix(".m")
    number = section.split(" ")[0] + ("d" if section.startswith("9.2 Derivative") else "")
    return f"{number} #{n}" + "*" * release


def apply(P, constraints, R, x, unsupported, legacy, tests: bool = True) -> Readings:
    """With `tests` false, the condition that an earlier rule leaves to this one is left out."""
    readings = Readings(P, constraints, R, x, unsupported, key(legacy))
    readings.tests_kept = tests
    return readings.run()
