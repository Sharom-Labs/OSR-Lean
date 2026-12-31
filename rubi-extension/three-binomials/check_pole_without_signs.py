#!/usr/bin/env python3
"""Check the third-kind moment without conditions on signs (ThreeBinomialPoleComplex and ThreeBinomialPoleReal).

The new integral is checked through its integrand: a short Simpson primitive next to the substituted point
stands for any antiderivative, so the check covers the substitution and the factor in front of it.
"""
from collections import Counter
import random

import mpmath as mp

mp.mp.dps = 40
STEP = mp.mpf('1e-12')
rng = random.Random(20)
seen = Counter()


def on_cut(z):
    return abs(mp.im(z)) < mp.mpf('1e-20') and mp.re(z) <= 0


def rule(normalized, factors):
    a, b, c, d, e, f = factors
    s = mp.sqrt
    if normalized:
        q1 = lambda x: a*(c+d*x*x)/(c*(a+b*x*x))
        q2 = lambda x: a*(e+f*x*x)/(e*(a+b*x*x))
        factor = lambda x: a*s(c+d*x*x)*s(q2(x))/(c*s(e+f*x*x)*s(q1(x)))
        child = lambda y: y*y/((1-b*y*y)*s(1-(b*c-a*d)*y*y/c)*s(1-(b*e-a*f)*y*y/e))
    else:
        q1 = lambda x: (c+d*x*x)/(a+b*x*x)
        q2 = lambda x: (e+f*x*x)/(a+b*x*x)
        factor = lambda x: s(c+d*x*x)*s(q2(x))/(s(e+f*x*x)*s(q1(x)))
        child = lambda y: y*y/((1-b*y*y)*s(c/a+(d-b*c/a)*y*y)*s(e/a+(f-b*e/a)*y*y))
    return q1, q2, factor, child


def check(x, factors, normalized, directions):
    a, b, c, d, e, f = factors
    q1, q2, factor, child = rule(normalized, factors)
    chart = lambda t: t/mp.sqrt(a+b*t*t)
    y0 = chart(x)
    primitive = lambda y: (y-y0)*(child(y0)+4*child((y0+y)/2)+child(y))/6
    result = lambda t: factor(t)*primitive(chart(t))
    want = x*x/(mp.sqrt(a+b*x*x)*mp.sqrt(c+d*x*x)*mp.sqrt(e+f*x*x))
    for h in directions:
        h *= STEP
        assert abs((result(x+h)-result(x-h))/(2*h)-want) < mp.mpf('1e-15')*(1+abs(want)), (x, factors, normalized)
    return q1(x), q2(x)


for _ in range(200):
    z = [mp.mpc(rng.uniform(-3, 3), rng.uniform(-3, 3)) for _ in range(7)]
    for normalized in (True, False):
        q = check(z[0], z[1:], normalized, (1, 1j))
        assert not any(map(on_cut, q))
        seen['complex', normalized] += 1

# Real parameters of all signs. Where the integrand is real, the unnormalized quotients are positive, the factor is 1,
# and the result is real; a normalized quotient can be negative.
while seen['real'] < 200:
    x, *factors = [mp.mpf(rng.uniform(-3, 3)) for _ in range(7)]
    a, b, c, d, e, f = factors
    if min(a+b*x*x, c+d*x*x, e+f*x*x) < mp.mpf('1e-3'):
        continue
    q = check(x, factors, False, (1,))
    assert min(q) > 0 and abs(rule(False, factors)[2](x)-1) < mp.mpf('1e-30')
    assert mp.im(rule(False, factors)[3](x/mp.sqrt(a+b*x*x))) == 0
    q = check(x, factors, True, (1,))
    assert (min(q) > 0) == (a*c > 0 and a*e > 0)
    seen['real'] += 1
    seen['mixed signs'] += min(q) < 0
assert seen['mixed signs'] > 20
print('Third-kind moment without sign conditions:', dict(seen))
