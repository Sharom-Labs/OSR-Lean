#!/usr/bin/env python3
"""Check a genuine old-infinity pole that the affine charts cannot cover."""
from itertools import permutations

import sympy as sp

# x = ±i; the source radicals are Sqrt[1-x²], Sqrt[4-x²], Sqrt[9-x²].
# The coefficient x² becomes 1/t in the fixed reciprocal coordinate.
a, b, c = map(sp.Rational, ('1', '1/4', '1/9'))
t0 = -sp.S.One
assert all(r/t0 < 0 for r, _, _ in permutations((a, b, c)))
t, v, z = sp.symbols('t v z')
P = (t-a)*(t-b)*(t-c)
y0 = sp.sqrt(P.subs(t, t0))
center = a+(a-b)*(a-c)/(t0-a)
d = y0*(center-a)/(t0-a)
assert center not in (a, t0)
assert sp.simplify(d**2-P.subs(t, center)) == 0


def translate(t, y, d):
    slope = (y-d)/(t-center)
    V = slope**2+(a+b+c)-t-center
    return V, -y+slope*(t-V)


assert tuple(map(sp.simplify, translate(t0, y0, d))) == (a, 0)
assert tuple(map(sp.simplify, translate(a, 0, -d))) == (t0, y0)

# Invert the coefficient by multiplying by its conjugate in the
# translated cubic coordinate ring z²=P(v). Neither resulting rational
# germ has a pole at the translated anchor v=a.
Pv = P.subs(t, v)
f = sp.cancel((Pv+d**2)/(v-center)**2+a+b+c-v-center)
g = sp.cancel(2*d/(v-center)**2)
assert sp.cancel(translate(v, z, -d)[0]-(f+z*g)-(z**2-Pv)/(v-center)**2) == 0
D = sp.cancel(f**2-Pv*g**2)
assert D.subs(v, a) == 1
E, J = sp.cancel(f/D), sp.cancel(-g/D)
assert sp.cancel((f+z*g)*(E+z*J)-1-z**2*g*J+Pv*g*J) == 0
assert E.subs(v, a) == 1/t0
assert J.subs(v, a).is_finite

# The signed amplitude has nonzero derivative even at z=0.
delta = b-a
L2 = delta**2*(c-a)
assert sp.cancel(delta*sp.diff(P, t).subs(t, a)-L2) == 0
print('Complex re-centering: all old-infinity cuts fail; inverse descent and signed scale agree exactly')
