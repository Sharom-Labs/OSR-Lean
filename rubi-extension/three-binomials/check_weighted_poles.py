#!/usr/bin/env python3
"""Check the B5 weighted split and two one-pole primitives."""
import mpmath as mp
import sympy as sp

mp.mp.dps = 50


def check(primitive, integrand, points):
    for x in points:
        got = mp.diff(primitive, x, direction=1+1j if isinstance(x, mp.mpc) else 1)
        want = integrand(x)
        assert abs(got - want) < mp.mpf('1e-40') * (1 + abs(want)), (x, got, want)


# B5 specializations of the three symbolic-order work rows. The first
# recursion is the written pair split; only the final oracle uses cancel.
u = sp.Symbol('u')
U, V, N = 1 + u, 2 + u, 1 + 2*u


def weighted_split(p, q):
    if p and q:
        return weighted_split(p, q - 1) - weighted_split(p - 1, q)
    if p:
        return -1/U**p + 2/U**(p-1)
    if q:
        return -3/V**q + 2/V**(q-1)
    return N


def pole_primitive(x, r, j, reciprocal=False):
    m = mp.mpf('0.5')
    w = (2*x)**m
    if reciprocal:
        n = 1 - 2*j
        b = -(m+n)/2
        return x**n*w*mp.hyp2f1(j, b, b+1, r/x**2)/(m+n)
    b = (m+1)/2
    return (-r)**(-j)*x*w*mp.hyp2f1(j, b, b+1, x**2/r)/(m+1)


for q, (a, b) in enumerate((((-3, 3, -1), (3, 0, 0)),
                             ((-7, 4, -1), (7, 3, 0)),
                             ((-12, 5, -1), (12, 7, 3))), 1):
    split = sum(c/D**j for D, coefs in ((U, a), (V, b)) for j, c in enumerate(coefs, 1))
    assert sp.cancel(weighted_split(3, q) - split) == 0
    assert sp.cancel(split - N/(U**3*V**q)) == 0

    def weighted_primitive(x, reciprocal=False):
        return sum(c*pole_primitive(x, r, j, reciprocal)
                   for r, coefs in ((-1, a), (-2, b)) for j, c in enumerate(coefs, 1) if c)

    def weighted_source(x):
        return (2*x)**mp.mpf('0.5')*(1+2*x*x)/((1+x*x)**3*(2+x*x)**q)

    check(weighted_primitive, weighted_source, [mp.mpf('0.4'), mp.mpc('0.4', '0.3')])
    check(lambda x: weighted_primitive(x, True), weighted_source, [mp.mpc(0, 2)])

for j in range(1, 4):
    check(lambda x: pole_primitive(x, 1, j, True),
          lambda x: (2*x)**mp.mpf('0.5')/(x*x-1)**j, [mp.mpf('1.5')])
print('B5: three exact work-row specializations and 12 weighted derivative checks passed')

# A constant factor, a zero intercept, and a repeated nonzero pole.
assert sp.apart(3/(u*(1-u)**2), u) == 3/u - 3/(u-1) + 3/(u-1)**2


def mixed_primitive(x, reciprocal=False):
    m = mp.mpf('0.5')
    zero_pole = (2*x)**m/(x*(m-1))
    return 3*(zero_pole - pole_primitive(x, 1, 1, reciprocal)
              + pole_primitive(x, 1, 2, reciprocal))


def mixed_source(x):
    return 3*(2*x)**mp.mpf('0.5')/(x*x*(1-x*x)**2)


check(mixed_primitive, mixed_source, [mp.mpf('0.4'), mp.mpc('0.4', '0.3')])
check(lambda x: mixed_primitive(x, True), mixed_source, [mp.mpf('1.5')])

# Released §1.1.2.2 #39 uses the shifted power, not a split of (2*x)^m.
for x in (mp.mpf('0.4'), mp.mpc('0.4', '0.3')):
    m = mp.mpf('0.5')
    for j in range(1, 4):
        released = (2*x)**(m+1)/(2*(m+1))*mp.hyp2f1(j, (m+1)/2, (m+3)/2, x*x)
        assert abs(released - (-1)**j*pole_primitive(x, 1, j)) < mp.mpf('1e-45')
print('B5: mixed constant, zero-pole and repeated-pole split and released direct terminal checked')
