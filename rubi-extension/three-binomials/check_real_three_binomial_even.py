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

# All three intercepts are positive and the least branch is t=0. Thus
# the reciprocal coordinate 1/t diverges, even though the source is regular.
roots = (mp.mpf(1)/9, mp.mpf(1)/4, mp.mpf(1))
a, b, c = roots
k = (b-a)/(c-a)
scale = 1/mp.sqrt(36*(c-a))
w = mp.mpf(1)/2
v0 = 1/w
Y0 = mp.sqrt(w*(1-w)*(4-w)*(9-w))
right = primitive(roots, 36, v0, v0*v0*Y0, 1, 0, [])
limit = 2*scale*mp.ellipk(k)


def joined_quartic(x):
    # Evaluate the complementary amplitude without subtracting from 1.
    t = x*x
    phi = mp.pi/2-mp.asin(mp.sqrt((1-b)*t/(1-b*t)))
    return mp.sign(x)*scale*(mp.ellipk(k)-mp.ellipf(phi, k))


for x in map(mp.mpf, ('-0.4', '0', '0.4')):
    if x:
        anchored = mp.sign(x)*(limit-right(1/(x*x)))/2
        assert abs(joined_quartic(x)-anchored) < mp.mpf('1e-58'), x
    expected = 1/(mp.sqrt(1-x*x)*mp.sqrt(4-x*x)*mp.sqrt(9-x*x))
    assert abs(mp.diff(joined_quartic, x)-expected) < mp.mpf('1e-55'), x
print('Real even quartic: fixed reciprocal anchor and three endpoint derivative checks passed')

# Third kind at the image of infinity with exactly one negative intercept.
# The exterior amplitude is signed by x, not by a principal sqrt of x².
def exterior_pole(x):
    w = mp.sqrt(3*x*x-1)/(2*x)
    return mp.ellippi(mp.mpf(4)/3, mp.asin(w), mp.mpf(4)/5)/(3*mp.sqrt(10))


for x in map(mp.mpf, ('-2', '-1', '1', '2')):
    expected = x*x/(mp.sqrt(1+x*x)*mp.sqrt(2+4*x*x)*mp.sqrt(3*x*x-1))
    assert abs(mp.diff(exterior_pole, x)-expected) < mp.mpf('1e-55'), x

# Dropping just one sign test leaves regular real radicands but makes the
# advertised real expression undefined. The last case is a complex input
# satisfying all three intercept tests, with a vanishing chart scale.
for aa, cc in ((-1, 2), (1, -2)):
    assert min(aa+4, cc+16, -1+12) > 0
    assert min(aa, cc) < 0
assert (1+sp.Rational(3, 9))/(2*sp.Rational(1, 9)) == 6  # e=+1, x=1/3
z2 = (1+sp.I)**2
assert all(sp.im(g.expand()) != 0 for g in (1-z2, 1+z2, -1+z2))
assert 1-(-1)*(-1) == 0
def varying_slope_primitive(x):
    left = 3+x  # Replacing b by x violates FreeQ.
    w = mp.sqrt(3*x*x-1)/(mp.sqrt(left)*x)
    return mp.ellippi(left/3, mp.asin(w), left/5)/(3*mp.sqrt(10))


assert abs(mp.diff(varying_slope_primitive, mp.mpf(1))-mp.mpf(1)/mp.sqrt(24)) > mp.mpf('1e-4')
print('Real exterior pole: both real components and guard witnesses checked')
