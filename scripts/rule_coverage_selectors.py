"""Numerical comparison may ignore rule-selection tests, never arithmetic tests."""
from rubi_reading.context import TESTS, VALUES
from rule_coverage_programs import binary_log_chart, conditional_divisions, equal_function_roles, finite_program
from rubi_shapes import MATCH_TESTS, SHAPES, heads, rewrite, walk
from rubi_state.boolean_tests import is_heuristic
from rubi_state.lean_terms import ff
from rubi_state.symbols import FORM_TESTS, GUARDS, INTEGRABILITY, OPTIONS
from rubi_state.terms import subst_term
from status_inventory import parse_full_form


def relax(t, omitted, extra, neg=False):
    if isinstance(t, list) and t:
        head, *args = t
        if head == 'PiecewiseLinearQ' and len(args) > 2:
            return relax(['And', *([head, f, args[-1]] for f in args[:-1])], omitted, extra, neg)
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
        # A negative independence test only asks that Rubi avoid an earlier
        # branch: the point evaluator still treats the wildcard as a function.
        moving = neg and head == 'FreeQ' and len(args) == 2 and all(isinstance(a, str) for a in args)
        if known or option or moving or is_heuristic(t):
            omitted.append(['Not', t] if neg else t)
            return 'True'
    return ['Not', t] if neg else t


def affine(t, x):
    """Split a literal affine argument without evaluating any unbound function."""
    if x not in list(walk(t)):
        return t, 0
    if t == x:
        return 0, 1
    if not isinstance(t, list):
        return None
    head, *arms = t
    if head == 'Add':
        parts = [affine(a, x) for a in arms]
        if all(p is not None for p in parts):
            return tuple(['Add', *c] for c in zip(*parts))
    if head in ('Times', 'Multiply'):
        moving = [a for a in arms if x in list(walk(a))]
        if len(moving) == 1 and (parts := affine(moving[0], x)) is not None:
            constants = [a for a in arms if x not in list(walk(a))]
            return tuple(['Multiply', *constants, c] for c in parts)
    return None


def positive_trig_factors(term, x):
    """A trig factor with positive real offset and slope is not rescaled.

    Do not use this chart for named constants such as Pi (which can shift
    trig phases), imaginary scales, or functions whose arguments are opaque.
    """
    t = term
    while isinstance(t, list) and t[0] == 'Power' and isinstance(t[2], int) and t[2] != 0:
        t = t[1]
    if not isinstance(t, list) or t[0] not in {'Sin', 'Cos', 'Tan', 'Cot', 'Csc', 'Sec'} or len(t) != 2:
        return None
    linear = affine(t[1], x)
    if linear is None:
        return None
    if any(isinstance(a, str) and a in {'Pi', 'I', 'E', 'Infinity'} for a in walk(t[1])):
        return None
    if not heads(t[1]) <= {'Add', 'Multiply', 'Times', 'Power'}:
        return None
    offset, slope = linear
    return [['GtQ', offset, 0], ['GtQ', slope, 0]]


def inert_sine_chart(pattern, conditions, result):
    """Give a concrete interpretation to a positive, named InertTrigQ test."""
    if not isinstance(conditions, list) or conditions[0] != 'List':
        return pattern, conditions, result
    names = {c[1] for c in conditions[1:] if isinstance(c, list) and len(c) == 2 and
             c[0] == 'InertTrigQ' and isinstance(c[1], str) and c[1] + '_' in heads(pattern)}
    if not names or heads(result) & {'DeactivateTrig', 'SubstFor', 'FunctionOfTrig'}:
        return pattern, conditions, result
    # Keep conditions that inspect the function symbol in a second way; a
    # single concrete interpretation is only justified by this direct test.
    remaining = [c for c in conditions[1:] if c not in [['InertTrigQ', f] for f in names]]
    if any(isinstance(v, str) and v in names for tree in (pattern, result, *remaining) for v in walk(tree)):
        return pattern, conditions, result

    def specialize(t):
        if isinstance(t, list) and isinstance(t[0], str) and t[0].removesuffix('_') in names:
            return ['sin', *t[1:]]
        return t

    def activate(t):
        if isinstance(t, list) and t[0] == 'ActivateTrig' and len(t) == 2:
            return rewrite(t[1], lambda v: ['Sin', *v[1:]] if isinstance(v, list) and v[0] == 'sin' else v)
        return t

    return rewrite(pattern, specialize), rewrite(['List', *remaining], specialize), rewrite(rewrite(result, specialize), activate)


def numerical_inputs(src, *, program_charts=False):
    """Read the printed expression, optionally on exact fibres of helpers."""
    omitted = []
    p, tests, result = inert_sine_chart(*(parse_full_form(v) for v in src))
    # FunctionOfQ is structural when a substitution depends on the
    # decomposition it finds. Otherwise this test only chooses a rule.
    extra = {'FunctionOfQ', 'FunctionOfExponentialQ'} if not heads(result) & {
        'SubstFor', 'FunctionOfTrig', 'FunctionOfExponential'} else set()
    if isinstance(tests, list) and tests[0] == 'List':
        # For a PiecewiseLinearQ formula the concrete affine chart covers
        # the calculation on one piece, not Rubi's selection of that piece.
        piecewise = {(v, c[-1]) for c in tests[1:] if isinstance(c, list) and
                     c[0] == 'PiecewiseLinearQ' and isinstance(c[-1], str)
                     for v in c[1:-1] if isinstance(v, str)}
        kept = ['List']
        for c in tests[1:]:
            if (isinstance(c, list) and c[:1] == ['Not'] and len(c) == 2 and
                    isinstance(c[1], list) and c[1][:1] == ['LinearQ'] and len(c[1]) == 3 and
                    all(isinstance(v, str) for v in c[1][1:]) and tuple(c[1][1:]) in piecewise):
                omitted.append(c)
            else:
                kept.append(c)
        tests = kept
    x = p[2].split('_')[0] if isinstance(p, list) and len(p) == 3 and isinstance(p[2], str) else None
    chart = []
    if program_charts and x is not None:
        result, chart = finite_program(result, x)
        result, guessed_recognizers = conditional_divisions(result, x)
        omitted.extend(guessed_recognizers)
        if guessed_recognizers:
            p, tests, result = equal_function_roles(p, tests, result, x)
        if isinstance(tests, list) and tests[:1] == ['List']:
            tests = ['List', *map(binary_log_chart, tests[1:])]
    c = relax(tests, omitted, extra)

    def embedded(t):
        if not isinstance(t, list):
            return t
        if x is not None and t[0] == 'With' and len(t) == 3 and isinstance(t[1], list) and t[1][:1] == ['List']:
            locals0 = t[1][1:]
            if (locals0 and all(isinstance(a, list) and a[:1] == ['Set'] and len(a) == 3 and
                               isinstance(a[1], str) and positive_trig_factors(a[2], x)
                               for a in locals0) and not heads(t[2]) & {'With', 'Module', 'Block', 'Sum'}):
                # These are scalar-free trig expressions, not shared integral
                # values. Expose their functions to the FreeFactors chart.
                return rewrite(subst_term(t[2], {a[1]: a[2] for a in locals0}), embedded)
        if t[0] == 'ActivateTrig' and len(t) == 2 and isinstance(t[1], str):
            # All concrete wildcard functions in this scanner are active.
            return t[1]
        if t[0] in ('FreeFactors', 'NonfreeFactors') and len(t) == 3 and isinstance(t[2], str):
            if guards := positive_trig_factors(t[1], t[2]):
                chart.extend(g for g in guards if g not in chart)
                return 1 if t[0] == 'FreeFactors' else t[1]
        if (t[0] in {'RationalFunctionExpand', 'FunctionExpand', 'NormalizeIntegrand'} and
                len(t) >= 2 and not heads(t[1]) & {'Int', 'IntHide', 'Subst'}):
            return VALUES[t[0]](*t[1:])
        if t[0] in ('IntegerPart', 'FractionalPart', 'Numer', 'Denom') and len(t) == 2:
            return [dict(IntegerPart='IntPart', FractionalPart='FracPart',
                         Numer='Numerator', Denom='Denominator')[t[0]], t[1]]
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
    if chart:
        c = ['List', *c[1:], *chart] if isinstance(c, list) and c[0] == 'List' else ['List', c, *chart]
    return (ff(p), ff(c), ff(rhs)), omitted
