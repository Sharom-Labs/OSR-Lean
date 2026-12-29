"""Numerical comparison may ignore rule-selection tests, never arithmetic tests."""
from rubi_reading.context import TESTS
from rubi_shapes import MATCH_TESTS, rewrite
from rubi_state.boolean_tests import is_heuristic
from rubi_state.lean_terms import ff
from rubi_state.symbols import FORM_TESTS, GUARDS, INTEGRABILITY, OPTIONS
from status_inventory import parse_full_form


def relax(t, omitted, neg=False):
    if isinstance(t, list) and t:
        head, *args = t
        if head == 'Not' and len(args) == 1:
            return relax(args[0], omitted, not neg)
        if head in ('List', 'And', 'Or'):
            if neg:
                head = 'And' if head == 'Or' else 'Or'
            arms = [relax(a, omitted, neg) for a in args]
            # Keep the original top-level List: FreeQ records parameter roles.
            if head == 'Or' and 'True' in arms:
                return 'True'
            return [head, *arms]
        known = isinstance(head, str) and head in TESTS | FORM_TESTS | GUARDS | INTEGRABILITY | MATCH_TESTS
        option = head == 'TrueQ' and len(args) == 1 and isinstance(args[0], str) and args[0] in OPTIONS
        if known or option or is_heuristic(t):
            omitted.append(['Not', t] if neg else t)
            return 'True'
    return ['Not', t] if neg else t


def numerical_inputs(src):
    """Read the same pattern and RHS, peeling only inert Identity wrappers."""
    pattern, conditions, rhs = src
    omitted = []
    c = relax(parse_full_form(conditions), omitted)
    rhs = rewrite(parse_full_form(rhs), lambda t: t[1] if isinstance(t, list) and t[0] == 'Identity' and len(t) == 2 else t)
    return (pattern, ff(c), ff(rhs)), omitted
