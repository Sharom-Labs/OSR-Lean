"""Numerical comparison may ignore rule-selection tests, never arithmetic tests."""
from rubi_reading.context import TESTS
from rubi_shapes import MATCH_TESTS, SHAPES, heads, rewrite
from rubi_state.boolean_tests import is_heuristic
from rubi_state.lean_terms import ff
from rubi_state.symbols import FORM_TESTS, GUARDS, INTEGRABILITY, OPTIONS
from status_inventory import parse_full_form


def relax(t, omitted, extra, neg=False):
    if isinstance(t, list) and t:
        head, *args = t
        if head == 'Not' and len(args) == 1:
            return relax(args[0], omitted, extra, not neg)
        if head in ('List', 'And', 'Or'):
            if neg:
                head = 'And' if head == 'Or' else 'Or'
            arms = [relax(a, omitted, extra, neg) for a in args]
            # Keep the original top-level List: FreeQ records parameter roles.
            if head == 'Or' and 'True' in arms:
                return 'True'
            return [head, *arms]
        known = isinstance(head, str) and head in TESTS | FORM_TESTS | GUARDS | INTEGRABILITY | MATCH_TESTS | extra
        option = head == 'TrueQ' and len(args) == 1 and isinstance(args[0], str) and args[0] in OPTIONS
        if known or option or is_heuristic(t):
            omitted.append(['Not', t] if neg else t)
            return 'True'
    return ['Not', t] if neg else t


def numerical_inputs(src):
    """Read the same pattern and RHS, peeling only inert Identity wrappers."""
    pattern, conditions, rhs = src
    omitted = []
    result = parse_full_form(rhs)
    # FunctionOfQ is structural when a substitution depends on the
    # decomposition it finds. Otherwise this test only chooses a rule.
    extra = {'FunctionOfQ', 'FunctionOfExponentialQ'} if not heads(result) & {
        'SubstFor', 'FunctionOfTrig', 'FunctionOfExponential'} else set()
    c = relax(parse_full_form(conditions), omitted, extra)
    def embedded(t):
        if not isinstance(t, list):
            return t
        if t[0] == 'Identity' and len(t) == 2:
            return t[1]
        if t[0] == 'Condition' and len(t) == 3:
            # A shape test of a computed expression gates the rearrangement.
            # Keep it if the RHS calls a helper that extracts the shape.
            safe = SHAPES if not heads(result) & {
                'BinomialDegree', 'TrinomialDegree', 'GeneralizedTrinomialDegree',
                'BinomialParts', 'TrinomialParts', 'GeneralizedTrinomialParts'} else set()
            return [t[0], t[1], relax(t[2], omitted, extra | safe)]
        return t
    rhs = rewrite(result, embedded)
    return (pattern, ff(c), ff(rhs)), omitted
