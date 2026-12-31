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

# The parameter can be negative (work 12791) or zero; neither case needs
# a different head. The amplitude is signed by x on each real component.
def exterior_pole(x, a, b, c, d, e, f):
    left = f-e*b/a
    right = c*f-e*d
    w = mp.sqrt(e+f*x*x)/(mp.sqrt(left)*x)
    return (-e/f)*mp.ellippi(left/f, mp.asin(w), c*left/right)/mp.sqrt(a*right)


for coeffs, points in (
    ((1, 1, 2, 4, -1, 3), ('-2', '-1', '1', '2')),
    ((9, -1, -1, 1, -4, 1), ('-2.9', '-2.1', '2.1', '2.9')),
    ((1, 1, 0, 2, -1, 3), ('-2', '-1', '1', '2')),
):
    a, b, c, d, e, f = map(mp.mpf, coeffs)
    assert a > 0 and e < 0 and c*f-e*d > 0
    for x in map(mp.mpf, points):
        Y = mp.sqrt(a+b*x*x)*mp.sqrt(c+d*x*x)*mp.sqrt(e+f*x*x)
        got = mp.diff(lambda t: exterior_pole(t, a, b, c, d, e, f), x)
        assert abs(got-x*x/Y) < mp.mpf('1e-55'), (coeffs, x)

# Dropping a sign test can leave the source regular but the result undefined.
assert min(-1+4, 2+16, -1+12) > 0  # a=-1, x=2: sqrt(a) not real.
assert min(1+4, -2+24, -1+12) > 0 and (-2)*3-(-1)*6 == 0  # D=0, V=2*W.
assert min(1+sp.Rational(1, 9), 2+sp.Rational(4, 9), 1+sp.Rational(3, 9)) > 0
assert (1+sp.Rational(3, 9))/(2*sp.Rational(1, 9)) == 6  # e=+1, x=1/3.
z2 = (1+sp.I)**2
assert all(sp.im(g.expand()) != 0 for g in (1-z2, 1+z2, -1+z2))
assert 1-(-1)*(-1) == 0  # The complex source is regular but L=0.

# Replacing b by x violates FreeQ; the parameter then has a nonzero derivative.
assert abs(mp.diff(lambda x: exterior_pole(x, 1, x, 2, 4, -1, 3), mp.mpf(1))
           -mp.mpf(1)/mp.sqrt(24)) > mp.mpf('1e-4')
print('Real exterior pole: three intercept patterns, both components, and all guard witnesses checked')
