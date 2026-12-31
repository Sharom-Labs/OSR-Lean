#!/usr/bin/env python3
"""Signed real cubic endpoint after the released zero-intercept collection."""
import mpmath as mp
import sympy as sp

mp.mp.dps = 65
s = sp.Symbol('s', nonnegative=True)  # Sin[phi]^2
k = sp.Rational(3, 4)
# Multiplying d(tan(phi)*Q - EllipticE(phi,k))/dphi by Q leaves
# (1-k)*tan(phi)^2, where Q^2 = 1-k*sin(phi)^2.
assert sp.cancel((1-k*s)/(1-s)-k*s-(1-k*s)-(1-k)*s/(1-s)) == 0


def moment(x):
    phi = mp.atan(x)
    m = mp.mpf(3)/4
    q = mp.sqrt(1-m*mp.sin(phi)**2)
    return (x*q-mp.ellipe(phi, m))/(2*(1-m))


# Source x^3/(sqrt(x²)*sqrt(1+x²)*sqrt(4+x²)) has the extension below.
for x in map(mp.mpf, ('-0.7', '-0.01', '0', '0.01', '0.7')):
    y = mp.sqrt(1+x*x)*mp.sqrt(4+x*x)
    assert abs(mp.diff(lambda u: mp.sign(u)*moment(u), x)-x*abs(x)/y) < mp.mpf('1e-55')

# At collected weight zero the source tends to different values from the
# two sides. The same F primitive with opposite signs gives a cusp.
for x in (mp.mpf('-1e-8'), mp.mpf('1e-8')):
    jump_source = mp.sign(x)/(mp.sqrt(1+x*x)*mp.sqrt(4+x*x))
    assert abs(jump_source-mp.sign(x)/2) < mp.mpf('1e-15')
print('Signed cubic at zero: exact second-kind reduction, joined derivative, and jump witness passed')

# The same sign join works when the two remaining roots coalesce or one
# base becomes constant. Both replacements are elementary in x.
for d, bare in ((4, lambda x: (x-mp.atan(x))/2),
                (0, lambda x: (x*mp.sqrt(1+x*x)-mp.asinh(x))/4)):
    for x in map(mp.mpf, ('-0.7', '0', '0.7')):
        y = mp.sqrt(1+x*x)*mp.sqrt(4+d*x*x)
        expected = x*abs(x)/y
        assert abs(mp.diff(lambda u: mp.sign(u)*bare(u), x)-expected) < mp.mpf('1e-55')
print('Signed odd source at zero: proportional and constant cases checked')
