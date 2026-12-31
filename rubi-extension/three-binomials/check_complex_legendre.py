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
