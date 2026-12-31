#!/usr/bin/env python3
"""Original-variable complex cubic with odd monomial order."""
import mpmath as mp
import sympy as sp

from check_formulas import check, legendre, reduce_hermite, u

k = sp.Rational(1, 3)
Q = u*(1-u)*(1-k*u)
t = u+1
assert sp.expand((1-t)*(2-t)*(4-t)+3*Q) == 0
H, affine, poles = reduce_hermite(1/t, Q)
assert H == 0 and affine.is_zero and poles == {(-1, 1): 1}

mp.mp.dps = 65
L = mp.sqrt(-3)


def source_root(x):
    return mp.sqrt(1-x*x)*mp.sqrt(2-x*x)*mp.sqrt(4-x*x)


for j, x0 in ((0, mp.mpc(0)), (0, mp.mpc('0.4', '0.1')), (-1, mp.mpc('0.5', '0.1'))):
    u0 = x0*x0-1
    ell, Z = legendre(t**j, k, u0)
    for sheet in (1, -1):
        sigma = L*Z(u0)/(sheet*source_root(x0))
        assert abs(sigma**2-1) < mp.mpf('1e-50')
        check('fixed complex odd-weight cubic', lambda x: sigma/(2*L)*ell(x*x-1),
              lambda x: x**(2*j+1)/(sheet*source_root(x)), [x0])
print('Fixed complex odd-weight cubic: exact curve and pole checks and six derivative checks passed')
