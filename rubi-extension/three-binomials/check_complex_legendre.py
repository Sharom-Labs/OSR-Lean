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
