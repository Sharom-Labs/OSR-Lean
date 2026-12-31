#!/usr/bin/env python3
"""Check the two-radical finite-pole terminal and its fixed-chart guards."""
import mpmath as mp
import sympy as sp

from check_rubi_agreement import rubi, term, written_rules

mp.mp.dps = 50
rule = next(rubi(src) for name, src in written_rules() if name == 'TwoBinomialFinitePole')


def guard(cond, env):
    op, *args = cond
    if op == 'or':
        return any(guard(arg, env) for arg in args)
    a, b = (sp.sympify(term(arg, env)) for arg in args)
    return {'gt': lambda: a > b, 'ge': lambda: a >= b, 'ne': lambda: a != b}[op]()


def conditions(a, b, c, d, e, f):
    env = dict(a=a, b=b, c=c, d=d, e=e, f=f)
    return [bool(guard(cond, env)) for cond in rule['conditions']]


def primitive(alpha, gamma, delta, x):
    gap = gamma-alpha
    phi = mp.asin(mp.sqrt(gap)*x/mp.sqrt(1+gamma*x*x))
    k, n = gamma/gap, (gamma-delta)/gap
    return (gamma*mp.ellipf(phi, k)-delta*mp.ellippi(n, phi, k))/(mp.sqrt(gap)*(gamma-delta))


# Inside the old interval, outside it on either side, and at its lower endpoint.
for slopes in [(-1, 2, 1), (2, 3, 1), (-3, -2, -1), (1, 2, 1)]:
    aa, gg, dd = slopes
    assert all(conditions(1, aa, 1, gg, 1, dd))
    alpha, gamma, delta = (mp.mpf(k) for k in slopes)
    for x in (mp.mpf('-0.5'), mp.mpf('0'), mp.mpf('0.5'), mp.mpc('0.3', '0.2'), mp.j/2):
        expected = 1/((1+delta*x*x)*mp.sqrt(1+alpha*x*x)*mp.sqrt(1+gamma*x*x))
        got = mp.diff(lambda t: primitive(alpha, gamma, delta, t), x, direction=1+1j if x.imag else 1)
        assert abs(got-expected) < mp.mpf('1e-40'), (slopes, x, got, expected)

# Each omitted guard leaves the others true; the two complex cut witnesses
# have nonzero pole factors and positive radical factors at x²=z.
for idx, coeffs in enumerate([(-1, 1, 1, 2, 1, 1), (1, -3, -1, 1, 1, -2),
                              (1, -1, 1, -1, 2, -1), (1, -1, 1, 2, 1, 2),
                              (4, -1, 1, 1, 1, -2), (4, -1, 1, 1, 1, 2)]):
    assert conditions(*coeffs) == [idx != n for n in range(len(rule['conditions']))], (idx, coeffs)
alpha = sp.Rational(-1, 4)
for z, delta in [(1, -2), (sp.Rational(-3, 4), 2)]:
    gamma = 1
    assert 1+alpha*z > 0 and 1+gamma*z > 0 and 1+delta*z != 0
    w_squared = (gamma-alpha)*z/(1+gamma*z)
    assert 1-(gamma-delta)/(gamma-alpha)*w_squared < 0
# Work 12516, with positive slopes 2, 3 on the radicals and 1 on the pole.
t = sp.Symbol('t')
assert sp.cancel(t*(1+2*t)*(1+3*t)/(1+t)-(6*t*t-t+2-2/(1+t))) == 0


def work_12516(x):
    U, V = mp.sqrt(1+2*x*x), mp.sqrt(1+3*x*x)
    phi = mp.asin(x/V)
    I0, IE = mp.ellipf(phi, 3), mp.ellipe(phi, 3)
    I2 = (x*U/V-(2*I0+IE)/3)/2
    I4 = (x*U*V-I0-10*I2)/18
    return 6*I4-I2+2*I0-2*primitive(mp.mpf(2), mp.mpf(3), mp.mpf(1), x)


for x in (mp.mpf('-0.5'), mp.mpf('0'), mp.mpf('0.5'), mp.mpc('0.3', '0.2')):
    expected = x*x*mp.sqrt(1+2*x*x)*mp.sqrt(1+3*x*x)/(1+x*x)
    got = mp.diff(work_12516, x, direction=1+1j if x.imag else 1)
    assert abs(got-expected) < mp.mpf('1e-40'), (x, got, expected)

print('Finite-pole terminal: twenty-four derivative checks and six guard witnesses passed')
