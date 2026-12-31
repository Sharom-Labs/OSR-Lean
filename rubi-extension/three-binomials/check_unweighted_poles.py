#!/usr/bin/env python3
"""Check the unweighted first/second-kind split and the work 12353 specialization."""
import mpmath as mp
import sympy as sp

x, c, d, e, f = sp.symbols('x c d e f')
assert sp.expand(f*(c+d*x**2)-d*(e+f*x**2)-(c*f-d*e)) == 0
# The determinant-zero witness is regular at x=1/2.
assert (c*f-d*e).subs({c: 1, d: 1, e: 2, f: 2}) == 0
assert (c+d*x**2).subs({c: 1, d: 1, x: sp.S.Half}) > 0

mp.mp.dps = 50
half = mp.mpf('0.5')


def chart(x):
    return mp.asin(2*x/mp.sqrt(1+3*x*x))


def first(x):
    return mp.ellipf(chart(x), half)/2


def second(x):
    return mp.ellipe(chart(x), half)/2


for x in (-half, 0, half, mp.mpc('0.3', '0.1'), mp.mpc('-0.4', '0.2')):
    u, v, w = 1-x*x, 1+x*x, 1+3*x*x
    y = mp.sqrt(u)*mp.sqrt(v)*mp.sqrt(w)
    direction = 1+2j if isinstance(x, mp.mpc) else 1
    for primitive, expected in ((first, 1/y), (second, v/(w*y)),
                                 (lambda t: (3*second(t)-first(t))/2, 1/(w*y))):
        got = mp.diff(primitive, x, direction=direction)
        assert abs(got-expected) < mp.mpf('1e-40'), (x, got, expected)

print('Unweighted split: exact coefficient identity and 15 derivative checks passed')
