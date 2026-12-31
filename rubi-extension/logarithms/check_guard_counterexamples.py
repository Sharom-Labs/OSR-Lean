#!/usr/bin/env python3
"""Check independent counterexamples to written logarithm rule selectors."""
from fractions import Fraction

from check_formulas import D, I, mp
from check_released_overlaps import shared
from check_rule_witnesses import E, M, Q, scale, value
from check_work_orders import has_log, normalize, residuals
from rubi_extension_match import at, eval_term, freeze


def conjunctions(t):
    if at(t, 'And'):
        return [g for a in t[1:] for g in conjunctions(a)]
    return [t]


def mobius_cases(name):
    stationary = 'Stationary' in name
    reciprocal = name.endswith('Reciprocal')
    varying = M['MobiusLogQuotient' + ('Reciprocal' if reciprocal else '')]
    constant_ratio = M['MobiusLogQuotientStationary' + ('Reciprocal' if reciprocal else '')]
    base = M[name] | {'k': 1}
    yield 'FreeQ', base | {'k': lambda x: 1+x}, D(0), False
    yield 'intercept', base | {'e': base['e']+D(1)/2}, D(0), False
    yield 'slope', base | {'f': base['f']+D(1)/2}, D(1)/8, False
    env = varying if stationary else constant_ratio
    yield 'determinant', env | {'k': 1}, D(0), not stationary
    if stationary:
        yield 'denominator slope', base | {'b': 0, 'd': 0, 'f': 0}, D(0), True


def derivative_failure(rule, target, coefficients, x, singular, *, real=True):
    pattern, result, guards = map(freeze, (rule.pattern[1], rule.result, rule.guards))
    guards = conjunctions(guards)
    env = {k: scale(v) for k, v in coefficients.items()}
    # Exactly the guard being tested must fail. Both written source logs
    # and all denominators remain regular at the test point.
    assert target in guards and all(value(g, env, x) == (g != target) for g in guards), (rule.name, target)
    assert mp.isfinite(value(pattern, env, x, real=real)), rule.name
    if singular:
        try:
            value(result, env, x, x, real=real)
        except ZeroDivisionError:
            return
        raise AssertionError((rule.name, target, 'expected a zero divisor'))
    h = D('1e-19')
    for step in (h, I*h):
        got = (value(result, env, x+step, x)-value(result, env, x-step, x))/(2*step)
        want = value(pattern, env, x)
        assert mp.isfinite(got) and abs(got-want) > D('1e-12'), (rule.name, target, got, want)


Q1_Q3 = {
    'LowerXOrder': {'m': 2, 'r': -D(3)/2},
    'RaiseXOrder': {'f': 0, 'u': 0},
    'FirstXOrder': {'r': -1},
}


def order_failure(rule, target, base, order):
    guards = conjunctions(freeze(rule.guards))
    env = base | {'m': order}
    assert all(value(g, env, D(1)) == (g != target) for g in guards)
    bare, log_child = [], []
    # Use exact arithmetic for the recurrence rather than a float as a
    # symbolic exponent in the literal result evaluator.
    exact = {**env, 'r': Fraction(-1, 2)}
    for child in residuals(eval_term(freeze(rule.result), exact)):
        (log_child if has_log(child) else bare).append(normalize(child))
    assert len(bare) == len(log_child) == 1
    monomial, = (t for t in log_child[0][1:] if at(t, 'Power') and t[1] == 'x')
    assert monomial[2] == order+(2 if order > 0 else -2)
    assert abs(monomial[2]) > abs(order)


def check_quadratic(rule, name):
    clauses = conjunctions(freeze(rule.guards))
    by_kind = {g[0]: g for g in clauses}
    assert len(by_kind) == len(clauses)
    coeffs, x = Q[name]
    base = dict.fromkeys('a b c f g m p u v'.split(), 1) | coeffs
    for key, env, singular in (
        ('FreeQ', base | {'a': lambda x: 1+x}, False),
        ('EqQ', base | {'u': 2}, False),
        ('NeQ', base | Q1_Q3[name], True),
    ):
        derivative_failure(rule, by_kind[key], env, D(x), singular)
    if name != 'FirstXOrder':
        lower = name == 'LowerXOrder'
        order_failure(rule, by_kind['IGtQ' if lower else 'ILtQ'], base, -3 if lower else 3)
    assert len(clauses) == (3 if name == 'FirstXOrder' else 4)
    return len(clauses)


Q2_BASES = {
    'LowerQuadraticOrderEvenBase', 'LowerQuadraticOrderReciprocalBase',
    'RaiseQuadraticOrderEvenBase', 'RaiseQuadraticOrderReciprocalBase',
}


def check_quadratic_base(rule, name):
    clauses = conjunctions(freeze(rule.guards))
    by_kind = {g[0]: g for g in clauses}
    coeffs, x = Q[name]
    base = dict.fromkeys('a b c f g p u v'.split(), 1) | coeffs
    derivative_failure(rule, by_kind['FreeQ'], base | {'a': lambda x: 1+x}, D(x), False)
    derivative_failure(rule, by_kind['EqQ'], base | {'u': 2}, D(x), False)
    lower = name.startswith('Lower')
    if not lower:
        derivative_failure(rule, by_kind['NeQ'], base | {'f': 0, 'u': 0}, D(x), True)
    exact = base | {'r': -1 if lower else Fraction(1, 2)}
    dropped = by_kind['IGtQ' if lower else 'ILtQ']
    assert all(value(g, {k: scale(v) for k, v in exact.items()}, D(x)) == (g != dropped)
               for g in clauses)
    # The old order is not a terminal; the written logarithmic child
    # moves in the wrong direction when the half-order selector is absent.
    child, = (t for t in residuals(eval_term(freeze(rule.result), exact)) if has_log(t))
    radical, = (t for t in child[1:] if at(t, 'Power') and at(t[1], 'Add'))
    order, new = exact['r'], radical[2]
    assert new == order+(-1 if lower else 1) and abs(new+Fraction(1, 2)) > abs(order+Fraction(1, 2))
    assert len(clauses) == (3 if lower else 4)
    return len(clauses)


def check_resonance(rule):
    name = 'RaiseQuadraticOrderAtXResonance'
    free, order, aligned, resonance, divisor = conjunctions(freeze(rule.guards))
    coeffs, x = Q[name]
    base = dict.fromkeys('a b c f g p u v'.split(), 1) | coeffs
    for target, env, singular in (
        (free, base | {'a': lambda x: 1+x}, False),
        (aligned, base | {'u': 2}, False),
        (resonance, base | {'r': Fraction(-1, 2)}, False),
        (divisor, base | {'f': 0, 'u': 0}, True),
    ):
        derivative_failure(rule, target, env, D(x), singular)
    # At m=1 the supposed resonance matches r=-1, and the written
    # denominator 2*(r+1)*f vanishes despite nonzero f.
    derivative_failure(rule, order, base | {'m': 1, 'r': -1}, D(x), True)
    return 5


def check_c_pole(rule):
    free, ratio = conjunctions(freeze(rule.guards))
    base = dict.fromkeys('a b c d e p'.split(), 1)
    derivative_failure(rule, free, base | {'a': lambda x: x}, D(2), False)
    env, x = base | {'e': -2, 'p': 2}, D(1)
    assert value(free, env, x) is True and value(ratio, env, x) is False
    assert mp.isfinite(value(freeze(rule.pattern[1]), env, x, real=True))
    try:
        value(freeze(rule.result), env, x, real=True)
    except AssertionError as exc:
        head, arguments = exc.args[0]
        assert (head, arguments) == ('Log', [-1]) or (head, arguments) == ('PolyLog', [2, 2])
    else:
        raise AssertionError('expected the direct affine pole formula to encounter a cut')
    return 2


def check_first_pole(rule):
    free, aligned, divisor = conjunctions(freeze(rule.guards))
    base = dict.fromkeys('a b c f g p u v'.split(), 1)
    for target, env, singular in (
        (free, base | {'a': lambda x: 1+x}, False),
        (aligned, base | {'u': 2}, False),
        (divisor, base | {'b': 0}, True),
    ):
        derivative_failure(rule, target, env, D(1), singular)
    return 3


def check_exponential(rule, name):
    clauses = conjunctions(freeze(rule.guards))
    by_kind = {g[0]: g for g in clauses}
    assert len(by_kind) == len(clauses)
    base = dict.fromkeys('a b c d e f m'.split(), 1) | {'a': 2, 'c': 0, 'm': 2} | E[name]
    x = D(1)/8
    real = not name.startswith(('TanLog', 'CotLog'))
    weighted = name.endswith('Weight')
    derivative_failure(rule, by_kind['FreeQ'], base | {'a': lambda t: base['a']+t-x}, x, False, real=real)
    derivative_failure(rule, by_kind['NeQ'], base | {('f' if weighted else 'd'): 0}, x, True, real=real)
    tested = {'FreeQ', 'NeQ'}
    if weighted:
        derivative_failure(rule, by_kind['IGtQ'], base | {'m': -1}, x, True, real=real)
        tested.add('IGtQ')
    if 'EqQ' in by_kind:
        derivative_failure(rule, by_kind['EqQ'], base | {'a': base['a']+D(1)/2}, x, False, real=real)
        tested.add('EqQ')
    if 'Reflected' in name:
        selector, env = 'LeQ', base | {'a': 1, 'b': -2, 'c': -1}
    elif name.endswith('ComplementDenominator'):
        selector, env = 'LeQ', base | {'a': 3, 'b': 1}
    elif name.endswith('ComplementBoth'):
        selector, env = 'GtQ', base | {'a': 1, 'b': 2}
    else:
        selector = None
    if selector is not None:
        tested.add(selector)
        target = by_kind[selector]
        assert all(value(g, env, x) == (g != target) for g in clauses)
        assert mp.isfinite(value(freeze(rule.pattern[1]), env, x, real=True))
        try:
            value(freeze(rule.result), env, x, anchor=x, real=True)
        except AssertionError as exc:
            head, arguments = exc.args[0]
            assert ((head == 'Log' and arguments[0] < 0) or
                    (head == 'PolyLog' and arguments[1] > 1)), (name, exc.args)
        else:
            raise AssertionError((name, selector, 'expected an auxiliary cut'))
    assert tested == by_kind.keys(), (name, tested, by_kind.keys())
    return len(clauses)


def main():
    prefix = 'rubiExtension03_06'
    count, seen = 0, set()
    q_count, q_seen = 0, set()
    q2_count, q2_seen = 0, set()
    pole_count, pole_seen = 0, set()
    e_count, e_seen = 0, set()
    for rule in shared.read_rules():
        if rule.name.startswith('rubiExtension03_05'):
            e_name = rule.name.removeprefix('rubiExtension03_05')
            e_count += check_exponential(rule, e_name)
            e_seen.add(e_name)
            continue
        if not rule.name.startswith(prefix):
            q_name = rule.name.removeprefix('rubiExtension03_04')
            if q_name in Q1_Q3:
                q_count += check_quadratic(rule, q_name)
                q_seen.add(q_name)
            elif q_name in Q2_BASES:
                q2_count += check_quadratic_base(rule, q_name)
                q2_seen.add(q_name)
            elif q_name == 'RaiseQuadraticOrderAtXResonance':
                q2_count += check_resonance(rule)
                q2_seen.add(q_name)
            elif q_name in ('AffineLogAtZero', 'FirstXOrderPole'):
                pole_count += (check_c_pole if q_name == 'AffineLogAtZero' else check_first_pole)(rule)
                pole_seen.add(q_name)
            continue
        name = rule.name.removeprefix(prefix)
        clauses = conjunctions(freeze(rule.guards))
        targets = dict(zip(('FreeQ', 'intercept', 'slope', 'determinant', 'denominator slope'), clauses))
        assert tuple(g[0] for g in clauses[:3]) == ('FreeQ', 'EqQ', 'EqQ')
        cases = list(mobius_cases(name))
        assert len(clauses) == len(cases)
        for label, env, x, singular in cases:
            derivative_failure(rule, targets[label], env, x, singular)
            count += 1
        seen.add(name)
    assert seen == M.keys()
    assert q_seen == Q1_Q3.keys()
    assert q2_seen == Q2_BASES | {'RaiseQuadraticOrderAtXResonance'}
    assert pole_seen == {'AffineLogAtZero', 'FirstXOrderPole'}
    assert e_seen == E.keys()
    print(f'{count} independent selector counterexamples for {len(seen)} Möbius rules')
    print(f'{q_count} independent selector counterexamples for Q1 and Q3')
    print(f'{q2_count} independent selector counterexamples for Q2')
    print(f'{pole_count} independent selector counterexamples for the first-order and affine poles')
    print(f'{e_count} independent selector counterexamples for {len(e_seen)} exponential rules')


if __name__ == '__main__':
    main()
