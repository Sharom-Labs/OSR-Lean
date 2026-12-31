"""Branch-dependent rule builders for trinomial factorization and terminals."""
import re

from rubi_extension_forms import RecordForm
from rubi_extension_lean_fields import canonical

SECTIONS = ('1.2.2.3.m', '1.2.2.4.m')


def complex_cuts(rule, result):
    if not rule.name.endswith('FactorComplex'):
        return ()
    # The original quotient retains the two written factors' principal phases.
    divisors = [t[1] for t in canonical(result)[2:]
                if isinstance(t, tuple) and t[0] == '.pow' and t[2] == -1]
    if len(divisors) != 1 or divisors[0][:2] != ('.app2', '.mul') or len(divisors[0]) != 4:
        raise ValueError(f'{rule.id}: expected a quotient with two powered factors')
    left, right = divisors[0][2:]
    if left[0] != '.pow' or right[0] != '.pow':
        raise ValueError(f'{rule.id}: expected two powered factors in the chart quotient')
    return left[1], right[1]


def shared_heads(rule, domain, heads, wanted):
    # The real cubic terminals share exactly one Legendre head bundle per
    # branch family; some members use only the first-kind head.
    if domain != 'real' or wanted != {'rubi1#EllipticF'}:
        return wanted
    shared = {
        'OSR.RubiExtension.Trinomials.CubicTerminals.momentHeads': ('CubicFirst', 'rubi1#EllipticE'),
        'OSR.RubiExtension.Trinomials.CubicTerminals.poleHeads': ('CubicPoleMinusOne|CubicPolePlusOne', 'rubi1#EllipticPi'),
    }.get(heads)
    if shared and re.fullmatch('rubiExtension01_02_02_04(?:' + shared[0] + ')', rule.name):
        return wanted | {shared[1]}
    return wanted


FORM = RecordForm(pattern_domain=False, constructor_fields=True, applied=True,
                  holds='HoldsForAllExponentsWithHeads', complex_cuts=complex_cuts,
                  shared_heads=shared_heads)
