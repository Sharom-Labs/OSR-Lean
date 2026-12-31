#!/usr/bin/env python3
"""Check a guard-satisfying derivative witness for each written .m rule.

This checks rule bodies after binding the pattern variables. It is not a Rubi
matcher or a corpus runner, and does not establish the domain of a head.
"""
from collections import defaultdict
from itertools import product
from pathlib import Path
import sys

import mpmath as m

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
from check_rubi_extension import read_rules
from rubi_extension_exponentials import schema

m.mp.dps = 45
EPS = m.mpf('1e-34')
FUNCTIONS = {name: getattr(m, name.lower()) for name in (
    'Sin Cos Tan Cot Sec Csc Sinh Cosh Tanh Coth Sech Csch Exp Log'.split())}
FUNCTIONS.update(Hypergeometric2F1=m.hyp2f1, AppellF1=m.appellf1)


class Unselected(Exception):
    pass


def close(a, b):
    return abs(a - b) < EPS * max(1, abs(a), abs(b))


def rule_terms():
    for rule in read_rules(ROOT):
        if schema(rule) is not None:
            yield rule.name, rule.pattern[1], rule.guards, rule.result


def contains(node, var):
    return any(contains(a, var) for a in node[1:]) if isinstance(node, list) else node == var


def evaluate(expr, env, residual):
    if not isinstance(expr, list):
        return m.mpf(expr) if isinstance(expr, int) else env[expr.rstrip('_.')]
    head, *args = expr

    def ev(node):
        return evaluate(node, env, residual)

    if head == 'With':
        bindings, value = args
        return evaluate(value, bind(bindings, env, residual), residual)
    if head == 'Condition':
        if not ev(args[1]):
            raise Unselected
        return ev(args[0])
    if head == 'Int':
        assert args[1] == 'x'
        return residual(lambda x: evaluate(args[0], env | {'x': x}, residual), env['x'])
    if head == 'FreeQ':
        return not contains(args[0], args[1])  # all pattern parameters are bound to constants
    if head in ('Coeff', 'LinearQ'):
        assert args in (['ex', 'x', 1], ['ex', 'x'])
        return env['slope'] if head == 'Coeff' else env['slope'] != 0
    if head == 'And':
        return all(ev(a) for a in args)
    if head == 'Not':
        return not ev(args[0])
    vals = [ev(a) for a in args]
    if head == 'Add':
        return sum(vals)
    if head == 'Multiply':
        return m.fprod(vals)
    if head == 'Power':
        return m.power(*vals)
    if head in ('EqQ', 'NeQ'):
        return close(*vals) == (head == 'EqQ')
    if head in ('GtQ', 'LtQ'):
        a, b = vals
        return a.imag == b.imag == 0 and (a.real > b.real if head == 'GtQ' else a.real < b.real)
    if head in ('IntegerQ', 'IGtQ', 'ILtQ'):
        a = vals[0]
        if abs(a.imag) >= EPS or not close(a.real, m.nint(a.real)):
            return False
        i = m.nint(a.real)
        return head == 'IntegerQ' or (i > vals[1] if head == 'IGtQ' else i < vals[1])
    return FUNCTIONS[head](*vals)


def bind(bindings, env, residual):
    assert bindings[0] == 'List'
    values = {}
    for op, key, val in bindings[1:]:
        assert op == 'Set' and key not in values
        values[key] = evaluate(val, env, residual)
    return env | values


def selected(guard, result, env, residual):
    if not evaluate(guard, env, residual):
        return False
    if result[0] == 'With':
        _, bindings, body = result
        if body[0] == 'Condition':
            return evaluate(body[2], bind(bindings, env, residual), residual)
    return True


def witnesses(name):
    circular = '04_07' in name
    minus = name.endswith('NegativeMode')
    sign = -1 if minus else 1
    k = m.j if circular else 1
    p = m.mpf(3) / 8
    n = m.mpf(5) / 8
    q = (p + 2 if name.endswith('ToReciprocal') else
         p if 'Equal' in name else -m.mpf(3) / 4)
    e = m.mpf(5) / 8
    if name.endswith(('AppellCscNegativeMode', 'AppellCschNegativeMode')):
        total = q - 1
    elif name.endswith(('AppellSecNegativeMode', 'AppellSechNegativeMode')):
        total = p - 1
    else:
        total = p + q
    rate = -(n + 2)*sign*k*e if 'RateOne' in name else m.mpf(7) / 8
    slopes = [rate]
    if minus and 'RateOne' not in name:
        if 'Sum' in name:
            slopes.insert(0, -n*k*e)
        elif 'Equal' in name:
            slopes.insert(0, -p*2*k*e)
        elif 'Appell' in name:
            slopes.insert(0, -total*k*e)
    # Check off the complex power cuts. For the real special-function chart,
    # choose the half-plane/half-line on which the coordinate is small.
    x = (m.mpc('0.4', -sign) if circular else m.mpc(sign, '0.3'))
    # Keep matched negative mode away from its real Gauss cut as well.
    for slope, g, f in product(slopes, (2, -2, 1, -1), (3, -3, 1, -1)):
        yield x, dict(E=m.e, I=m.j, Pi=m.pi, F=m.e, a=m.mpf('0.2'), b=e,
                      d=m.mpf('0.2'), e=e, f=m.mpf(f), g=m.mpf(g), n=n, p=p, q=q, slope=slope)


def check_rule(name, source, guard, result, earlier):
    for point, params in witnesses(name):
        def at(x):
            return params | {'x': x, 'ex': params['a'] + params['slope']*x}

        def no_residual(*_):
            raise AssertionError('unexpected nested integral')

        def value(expr, x):
            return evaluate(expr, at(x), no_residual)

        env = at(point)
        if not selected(guard, result, env, no_residual):
            continue
        if any(selected(g, r, env, no_residual) for g, r in earlier):
            continue
        # Only the value and first derivative of each residual are relevant.
        # Vary the arbitrary residual value to test the locally constant factor.
        for offset in (m.mpf(0), m.mpf(2)):
            def residual(density, x):
                return offset + (x - point)*density(point)

            def primitive(x):
                return evaluate(result, at(x), residual)

            expected = value(source, point)
            actual = m.diff(primitive, point)
            assert m.isfinite(actual) and close(actual, expected), (name, params, actual, expected)
        return
    raise AssertionError(f'{name}: no witness meets the selectors')


def check_reciprocal_cut_routes(rules):
    """Compose the parsed normalizer with the shared reciprocal primitive."""
    for primary, reciprocal, d, sign, scale in (
        ('Sin', 'Csc', 2*m.pi, 1, 2*m.j), ('Cos', 'Sec', 3*m.pi/2, -1, 2),
    ):
        _, source, guard, result = next(
            rule for rule in rules if rule[0].endswith(primary + reciprocal + 'ToReciprocal'))
        x, e, a, r = -m.j, m.mpf('0.6'), m.mpf('0.2'), m.mpf('0.7')
        p = m.mpf(3)/8
        n = 2
        rho = -2*m.j*e
        rate = r - m.j*n*e
        beta = rate/rho
        # The released argument is real > 1, whereas the opposite one is real < 1.
        released = sign*m.exp(2*m.j*(d+e*x))
        assert abs(released.imag) < EPS and released.real > 1

        def alternate(density, t):
            u = d+e*t
            z = sign*m.exp(-2*m.j*u)
            assert close(density(t), m.exp(r*t)*FUNCTIONS[reciprocal](u)**n)
            return scale**n * m.exp(-m.j*n*u+r*t)/rate * m.hyp2f1(n, beta, 1+beta, z)

        def env(t):
            return dict(x=t, F=m.e, d=d, e=e, p=p, q=p+n, f=2, g=3,
                        slope=r, ex=a+r*t)

        assert evaluate(guard, env(x), alternate)
        assert close(m.diff(lambda t: evaluate(result, env(t), alternate), x),
                     evaluate(source, env(x), alternate)), reciprocal


def check_fractional_reciprocal_gap(rules):
    """The shared chart cannot consume the half-order residual of 73231."""
    shared = next(rule for rule in read_rules(ROOT)
                  if rule.name == 'rubiExtension04_07ReciprocalGaussChart')
    assert ['IGtQ', 'n', 0] in shared.guards[1:]
    half = m.mpf(1)/2
    x, e = -m.j, m.mpf(3)/5
    params = dict(x=x, F=m.e, d=2*m.pi, e=e, p=half, q=half, f=2, g=3,
                  slope=1, ex=half+x)
    for suffix, angle, d, sign in [('CotSec', m.sin, 2*m.pi, 1),
                                    ('SinCsc', m.sin, 2*m.pi, 1),
                                    ('CosSec', m.cos, 3*m.pi/2, -1)]:
        # 73231 uses equal powers of cotangent and secant; the other two
        # cases have residual reciprocal order q-p = 1/2.
        env = params | {'d': d}
        if suffix != 'CotSec':
            env['q'] = 2*half
        u = d+e*x
        released = sign*m.exp(2*m.j*u)
        assert abs(released.imag) < EPS and released.real > 1
        if suffix == 'CotSec':
            assert close(m.csc(u)**half,
                         -(2*m.j)**half*m.exp(-m.j*half*u)
                         *(1-m.exp(-2*m.j*u))**(-half))
        if suffix != 'CotSec':
            _, _, guard, result = next(rule for rule in rules if rule[0].endswith(
                'Normalize' + suffix + 'ToReciprocal'))
            assert not selected(guard, result, env, None)
        _, _, guard, result = next(rule for rule in rules if rule[0].endswith('Normalize' + suffix))
        called = False

        def residual(density, t):
            nonlocal called
            called = True
            assert close(density(t), m.exp(env['ex'])*m.power(angle(env['d']+e*t), -half))
            return 1

        assert evaluate(guard, env, residual)
        evaluate(result, env, residual)
        assert called


if __name__ == '__main__':
    count = 0
    previous = defaultdict(list)
    rules = list(rule_terms())
    for name, source, guard, result in rules:
        earlier = previous[repr(source)]
        check_rule(name, source, guard, result, earlier)
        earlier.append((guard, result))
        count += 1
    assert count == 102, count
    print(f'{count} written rules: selectors and derivative witnesses checked')
    check_reciprocal_cut_routes(rules)
    print('73233 and 73236: positive integer specialization checked on the released cut')
    check_fractional_reciprocal_gap(rules)
    print('73231, 73233 and 73236: exposed half-order residual confirmed')
