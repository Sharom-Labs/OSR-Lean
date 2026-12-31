#!/usr/bin/env python3
"""Even weight, two half-orders, and one integer-order binomial."""
import mpmath as mp
import sympy as sp

from check_formulas import check, legendre, reduce_hermite, u

k = sp.Rational(1, 9)
P = -u*(u-1)*(u-9)
Q = u*(1-u)*(1-k*u)
assert sp.expand(P+9*Q) == 0
R = sp.cancel(u*(u-1)*(9-u)/(1+u))
assert sp.apart(R-sp.diff(P, u)/3, u) == 13*u/3-17+20/(1+u)
assert reduce_hermite(R, Q)[2] == {(-1, 1): 20}

mp.mp.dps = 65

# Work 12516, with nonreal anchors so the fixed chart is off its cuts.
for x0 in (mp.mpc('1.5', '0.2'), mp.mpc('-2.7', '0.1')):
    ell, Z = legendre(R, k, x0*x0)
    L = 3*mp.j
    for sheet in (1, -1):
        def radicals(x):
            return sheet*mp.sqrt(x*x-1)*mp.sqrt(9-x*x)

        sigma = L*Z(x0*x0)/(x0*radicals(x0))
        assert abs(sigma**2-1) < mp.mpf('1e-50')
        check('fixed complex even-weight cubic', lambda x: sigma/(2*L)*ell(x*x),
              lambda x: x*x*radicals(x)/(1+x*x), [x0])

# With nonnegative third order the point x=i has no pole, even though the
# integer-order factor vanishes and x² lies on the negative real axis.
x0 = mp.j
ell, Z = legendre((1+u), k, x0*x0)
assert not reduce_hermite(1+u, Q)[2]
for sheet in (1, -1):
    def radicals(x):
        return sheet*mp.sqrt(1-x*x)*mp.sqrt(9-x*x)

    sigma = 3*Z(x0*x0)/(x0*radicals(x0))
    assert abs(sigma**2-1) < mp.mpf('1e-50')
    check('fixed complex regular numerator zero', lambda x: sigma/6*ell(x*x),
          lambda x: (1+x*x)/radicals(x), [x0])

# The third factor is proportional to the first. No third-kind cut test
# survives at their common branch, even though the integer order is negative.
k = sp.Rational(1, 4)
Q = u*(1-u)*(1-k*u)
R = 1/(4*(1-u))
assert not reduce_hermite(R, Q)[2]
L = 2*mp.j
for x0 in (mp.mpc('0.7', '0.25'), mp.mpc('-1.2', '0.15')):
    ell, Z = legendre(R, k, -x0*x0)
    sigma = L*Z(-x0*x0)/(x0*mp.sqrt(1+x0*x0)*mp.sqrt(4+x0*x0))
    assert abs(sigma**2-1) < mp.mpf('1e-50')
    check('fixed complex common branch pole', lambda x: -sigma/(2*L)*ell(-x*x),
          lambda x: mp.sqrt(1+x*x)/(mp.sqrt(4+x*x)*(2+2*x*x)**2), [x0])
print('Fixed complex two-radical cubic: exact splits and eight derivative checks passed')
