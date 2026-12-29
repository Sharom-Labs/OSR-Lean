"""Assemble the branch-cut tables in their original precedence order."""

from __future__ import annotations

from .binomial_power_cuts import BINOMIAL_POWER_CUTS
from .elliptic_cuts import ELLIPTIC_CUTS, RADICAL_CUTS
from .inverse_hyperbolic_cuts import INVERSE_HYPERBOLIC_CUTS
from .inverse_trig_cuts import INVERSE_TRIG_CUTS
from .log_cuts import LOG_CUTS
from .normalized_power_cuts import NORMALIZED_POWER_CUTS
from .power_cuts import SINGLE_POWER_CUTS
from .quadratic_cuts import QUADRATIC_POWER_CUTS

BRANCH_CUTS = {
    **RADICAL_CUTS,
    **SINGLE_POWER_CUTS,
    **QUADRATIC_POWER_CUTS,
    **BINOMIAL_POWER_CUTS,
    **NORMALIZED_POWER_CUTS,
    **ELLIPTIC_CUTS,
    **INVERSE_TRIG_CUTS,
    **LOG_CUTS,
    **INVERSE_HYPERBOLIC_CUTS,
}
