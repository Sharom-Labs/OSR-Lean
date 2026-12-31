#!/usr/bin/env python3
"""Check fixed-chart complex residuals at a negative real anchor."""
import mpmath as mp
import sympy as sp

from check_formulas import check, fn, legendre, reduce_hermite, u

k = sp.Rational(2, 3)
Q = u*(1-u)*(1-k*u)
R = 1/u**2 + 2*u + 3/(u+2)
H, affine, poles = reduce_hermite(R, Q)
assert poles == {(-2, 1): 3}  # The branch pole at zero must disappear.
assert affine.degree() == 1
assert sp.cancel(Q*H.diff(u) + Q.diff(u)*H/2 + affine.as_expr() + 3/(u+2) - R) == 0

for anchor in (mp.mpc('-0.5'), mp.mpc('-0.5', '0.2')):
    for sheet in (1, -1):
        primitive, Y = legendre(R, k, anchor, sheet=sheet)
        check('fixed complex Legendre chart', primitive, lambda t: fn(R)(t)/Y(t), [anchor])
print('Fixed complex Legendre chart: one exact reduction and four derivative checks passed')

# Use the same fixed branch coordinate u=w² through w=0, with w in
# ArcSin rather than the principal square root of w². The branch pole
# at u=1 contributes a regular algebraic boundary at the endpoint.
boundary = 1/(u-1)
source = sp.cancel(Q*boundary.diff(u) + Q.diff(u)*boundary/2 + 2+3*u+4/(u+2))
H, affine, poles = reduce_hermite(source, Q)
assert sp.cancel(H-boundary) == 0
assert affine.as_expr() == 2+3*u
assert poles == {(-2, 1): 4}

h, source_value, parameter = fn(H), fn(source), mp.mpf(2)/3


def signed_root(w):
    return mp.sqrt(1-w*w)*mp.sqrt(1-parameter*w*w)


def signed_primitive(w):
    phi = mp.asin(w)
    first, second = mp.ellipf(phi, parameter), mp.ellipe(phi, parameter)
    third = mp.ellippi(-mp.mpf(1)/2, phi, parameter)
    return h(w*w)*w*signed_root(w)/2 + 2*first + 3*(first-second)/parameter + 2*third


check('signed fixed complex Legendre chart', signed_primitive,
      lambda w: source_value(w*w)/signed_root(w),
      [mp.mpc(0), mp.mpc('0.18', '0.32'), mp.mpc('-0.18', '-0.32')])
print('Signed chart: exact branch-pole reduction and derivatives at zero and two nonreal points')

# A genuine third-kind contribution after the fixed substitution x/sqrt(W).
# U=1+x², V=1+2x², W=2+8x², orders (1/2,-3/2,1/2).
# The pole from V is at a branch; only the image of old infinity survives.
source = (1-u)/((1-k*u)*(1-sp.Rational(4, 3)*u))
H, affine, poles = reduce_hermite(source, Q)
assert set(poles) == {(sp.Rational(3, 4), 1)}
assert sp.cancel(Q*H.diff(u) + Q.diff(u)*H/2 + affine.as_expr()
                 + sum(c/(u-r) for (r, _), c in poles.items()) - source) == 0
boundary = fn(H)
constant, linear = fn(affine.nth(0))(0), fn(affine.nth(1))(0)
residue = fn(poles[sp.Rational(3, 4), 1])(0)
scale = 1/mp.sqrt(6)
pole = mp.mpf(3)/4


def three_radical_primitive(x):
    w = x/mp.sqrt(2+8*x*x)/scale
    phi = mp.asin(w)
    first = mp.ellipf(phi, parameter)
    second = mp.ellipe(phi, parameter)
    third = mp.ellippi(1/pole, phi, parameter)
    return 2*scale*(boundary(w*w)*w*signed_root(w)/2 + constant*first
                    + linear*(first-second)/parameter - residue*third/pole)


check('signed three-radical pullback', three_radical_primitive,
      lambda x: mp.sqrt(1+x*x)*mp.sqrt(2+8*x*x)/mp.sqrt(1+2*x*x)**3,
      [mp.mpc(0), mp.mpc('0.13', '0.21'), mp.mpc('-0.13', '-0.21')])
print('Three-radical pullback: exact pole reduction and derivatives at zero and two nonreal points')
