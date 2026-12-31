#!/usr/bin/env python3
"""Check real cubic pullbacks for even and odd monomial order."""
import mpmath as mp
import sympy as sp

from check_real_split_cubic import primitive

mp.mp.dps = 65
t = sp.Symbol('t')

# Work 12516: x² sqrt(x²−1) sqrt(9−x²)/(1+x²).
# The numerator is t(t−1)(9−t); the degree-two term is an algebraic boundary.
P = -t*(t-1)*(t-9)
D = sp.Rational(2, 3)
R = sp.cancel(t*(t-1)*(9-t)/(1+t))
residual = sp.apart(R-D*sp.diff(P,t)/2, t)
assert residual == sp.Rational(13, 3)*t-17+20/(1+t)

for x in map(mp.mpf, ('-2.9', '-1.5', '1.5', '2.9')):
    def radicals(z):
        return mp.sqrt(z*z-1)*mp.sqrt(9-z*z)

    Y = x*radicals(x)
    F = primitive(tuple(map(mp.mpf, (0, 1, 9))), -1, x*x, Y,
                  -mp.mpf(17), mp.mpf(13)/3, [(-mp.mpf(1), mp.mpf(20))])

    def lifted(z):
        return ((mp.mpf(2)/3)*mp.sign(x)*mp.sqrt(z*z)*radicals(z)+F(z*z))/2

    got = mp.diff(lifted, x)
    expected = x*x*radicals(x)/(1+x*x)
    assert abs(got-expected) < mp.mpf('1e-55'), (x, got, expected)

# x³/√((1+x²)(1+2x²)(1+3x²)): the cubic affine part also works at x=0.
for x in map(mp.mpf, ('-1.2', '0', '0.7')):
    def Y(t):
        return mp.sqrt(1+t)*mp.sqrt(1+2*t)*mp.sqrt(1+3*t)

    F = primitive((-mp.mpf(1), -mp.mpf(1)/2, -mp.mpf(1)/3), 6, x*x, Y(x*x), 0, 1, [])
    got = mp.diff(lambda z: F(z*z)/2, x)
    assert abs(got-x**3/Y(x*x)) < mp.mpf('1e-55'), (x, got)

# A negative odd weight leaves a genuine nonbranch pole at t=0.
for x in map(mp.mpf, ('-2.2', '2.8')):
    def Y(t):
        return mp.sqrt(t-1)*mp.sqrt(t-4)*mp.sqrt(9-t)

    F = primitive(tuple(map(mp.mpf, (1, 4, 9))), -1, x*x, Y(x*x), 0, 0, [(mp.mpf(0), 1)])
    got = mp.diff(lambda z: F(z*z)/2, x)
    assert abs(got-1/(x*Y(x*x))) < mp.mpf('1e-55'), (x, got)
# The chart has a branch at t=0, but the source is regular there. The
# third binomial leaves a genuine Pi term along with both F and E.
R0 = (1+t)*(4+t)/(1+2*t)
assert sp.apart(R0, t) == t/2+sp.Rational(9, 4)+sp.Rational(7, 4)/(1+2*t)
F0 = primitive(tuple(map(mp.mpf, (-4, -1, 0))), 1, mp.mpf(1), mp.sqrt(10),
               mp.mpf(9)/4, mp.mpf(1)/2, [(-mp.mpf(1)/2, mp.mpf(7)/8)])


def joined_cubic(x):
    return mp.sign(x)*(F0(x*x)-F0(0))/2


for x in map(mp.mpf, ('-0.4', '0', '0.4')):
    expected = mp.sqrt(1+x*x)*mp.sqrt(4+x*x)/(1+2*x*x)
    assert abs(mp.diff(joined_cubic, x)-expected) < mp.mpf('1e-55'), x
print('Real binomial cubics: exact Hermite splits and twelve derivative checks passed')

# An integer-order factor meets a branch, but the cubic stays squarefree.
# U=1+t, V=4+t, W=2U with orders 1/2,-1/2,-2; the signed orders at
# the common coefficient root add to -1. The residual needs no Pi.
P = t*(t+1)*(t+4)
D = 1/(6*(t+1))
residual = sp.cancel(1/(4*(t+1))-(P*sp.diff(D, t)+sp.diff(P, t)*D/2))
assert residual == -t/12-sp.Rational(1, 12)
for x in map(mp.mpf, ('-1.3', '0.7')):
    Y = x*mp.sqrt((1+x*x)*(4+x*x))
    F = primitive(tuple(map(mp.mpf, (-4, -1, 0))), 1, x*x, Y,
                  -mp.mpf(1)/12, -mp.mpf(1)/12, [])

    def repeated_branch(z):
        T = z*z
        Z = mp.sign(x)*mp.sqrt(T*(1+T)*(4+T))
        return (Z/(6*(1+T))+F(T))/2

    expected = 1/(4*(1+x*x)**mp.mpf('1.5')*mp.sqrt(4+x*x))
    assert abs(mp.diff(repeated_branch, x)-expected) < mp.mpf('1e-55'), x
print('Coincident integer factor: exact branch-pole split and two derivative checks passed')

# A single anchored cubic primitive works through zero even when the
# integer factor meets a branch. These are the U=0 collision above and
# the zero-intercept numerator W=t, with the same underlying cubic.
for constant, linear, boundary, source in (
        (-mp.mpf(1)/12, -mp.mpf(1)/12, lambda t: 1/(6*(1+t)),
         lambda x: 1/(4*(1+x*x)**mp.mpf('1.5')*mp.sqrt(4+x*x))),
        (0, 1, lambda t: 0, lambda x: x*x/mp.sqrt((1+x*x)*(4+x*x)))):
    F = primitive(tuple(map(mp.mpf, (-4, -1, 0))), 1, mp.mpf(1), mp.sqrt(10),
                  constant, linear, [])

    def joined(t):
        v = t*t
        return mp.sign(t)*(F(v)-F(0)+boundary(v)*mp.sqrt(v*(1+v)*(4+v)))/2

    for x in map(mp.mpf, ('-0.4', '0', '0.4')):
        assert abs(mp.diff(joined, x)-source(x)) < mp.mpf('1e-55'), x
print('Endpoint with collected integer factor: six derivative checks passed')
