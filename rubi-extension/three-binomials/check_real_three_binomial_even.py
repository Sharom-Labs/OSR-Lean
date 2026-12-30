#!/usr/bin/env python3
"""Work 12791 on both exterior real intervals with two negative intercepts."""
import mpmath as mp
import sympy as sp

from check_real_split_cubic import primitive

mp.mp.dps = 65
v = sp.Symbol('v')
Q = 36*(v-sp.Rational(1, 9))*(v-sp.Rational(1, 4))*(v-1)
D = 1/v
residual = 81-18*v-11/v
assert sp.cancel((9-1/v)**2 - (sp.diff(D, v)*Q+D*sp.diff(Q, v)/2+residual)) == 0


def unsigned(x):
    t = x*x
    return mp.sqrt(t-1)*mp.sqrt(t-4)*mp.sqrt(9-t)


for x in map(mp.mpf, ('-2.9', '-2.5', '-2.1', '2.1', '2.5', '2.9')):
    v0 = 1/(x*x)
    sign = mp.sign(x)
    roots = (mp.mpf(1)/9, mp.mpf(1)/4, mp.mpf(1))
    F = primitive(roots, 36, v0, v0*v0*x*unsigned(x), 81, -18, [(mp.mpf(0), -11)])

    def antiderivative(z):
        w = 1/(z*z)
        Z = w*w*sign*mp.sqrt(z*z)*unsigned(z)
        return -(Z/w+F(w))/2

    expected = (9-x*x)**2/unsigned(x)
    got = mp.diff(antiderivative, x)
    assert abs(got-expected) < mp.mpf('1e-55'), (x, got, expected)
print('Work 12791 with two negative intercepts: exact Hermite split and six derivative checks passed')
