#!/usr/bin/env python3
"""A colliding pair of half-order binomials leaves a conic."""
import mpmath as mp
import sympy as sp

mp.mp.dps = 65
t, v = sp.symbols('t v')
P = t*(1+t)*(4+4*t)*(9-t)
S = 2*(1+t)
Q = t*(9-t)
assert sp.expand(P-S**2*Q) == 0
assert sp.gcd(Q, sp.diff(Q, t)) == 1
T = 9/(1+v*v)
assert sp.cancel((v*T)**2-Q.subs(t, T)) == 0
R = T/(2*(1+T))
assert sp.cancel(-2*R/(1+v*v)-(-1/(1+v*v)+1/(10+v*v))) == 0


def sheet(x):
    return mp.sqrt(9-x*x)/x


def integrand(x):
    return x*x/(mp.sqrt(1+x*x)*mp.sqrt(4+4*x*x)*mp.sqrt(9-x*x))


def real_primitive(x):
    z = sheet(x)
    s = mp.sqrt(10)
    return (-mp.atan(z)+mp.atan(z/s)/s)/2


for x in map(mp.mpf, ('-2.2', '-0.6', '0.6', '2.2')):
    assert abs(mp.diff(real_primitive, x)-integrand(x)) < mp.mpf('1e-55')

# Subtract the opposite constants on the two sides of the pole of the
# secant coordinate. The complementary arctangents evaluate this joined
# formula without a division by x, even at zero.
# In the original variable the degree-six radicand loses a whole
# quadratic square, not just a pair of roots in the t-chart.
u = sp.symbols('u')
original_rad = (1+u*u)*(4+4*u*u)*(9-u*u)
assert sp.expand(original_rad-(1+u*u)**2*(4*(9-u*u))) == 0
# After x/√(9−x²)=v, dx/√(9−x²)=dv/(1+v²).
T_joined = 9*v*v/(1+v*v)
assert sp.cancel(T_joined/(2*(1+T_joined)*(1+v*v))
                 - (1/(1+v*v)-1/(1+10*v*v))/2) == 0


def joined(x):
    y = x/mp.sqrt(9-x*x)
    s = mp.sqrt(10)
    return (mp.atan(y)-mp.atan(s*y)/s)/2


C = mp.pi*(-1+1/mp.sqrt(10))/4
for x in map(mp.mpf, ('-0.6', '0.6')):
    assert abs(joined(x)-(real_primitive(x)-mp.sign(x)*C)) < mp.mpf('1e-60')
assert joined(0) == 0
assert abs(mp.diff(joined, mp.mpf(0))-integrand(0)) < mp.mpf('1e-55')


for x in (mp.mpc('1.1', '0.3'), mp.mpc('-1.2', '0.4')):
    v0 = sheet(x)

    def quadratic(z, s):
        p = mp.j*s
        return (mp.log((z-p)/(v0-p))-mp.log((z+p)/(v0+p)))/(2*p)

    def primitive(z):
        w = sheet(z)
        return (-quadratic(w, 1)+quadratic(w, mp.sqrt(10)))/2

    assert abs(mp.diff(primitive, x, direction=mp.mpc(2, 1))-integrand(x)) < mp.mpf('1e-55')
print('Coincident radicals: exact square removal and secant split; seven derivative checks passed')

# Work in the original variable: the repeated quadratic removes the
# whole radicand, and the regular origin needs no endpoint gluing.
assert sp.cancel(1/(2*(1+t)*(1+2*t))+1/(2*(1+t))-1/(1+2*t)) == 0


def rational_at_zero(x):
    return -mp.atan(x)/2+mp.atan(mp.sqrt(2)*x)/mp.sqrt(2)


for x in (mp.mpf(0), mp.mpf('-0.3'), mp.mpc('0.3', '0.2')):
    y = 1/(mp.sqrt(1+x*x)*mp.sqrt(4+4*x*x)*(1+2*x*x))
    assert abs(mp.diff(rational_at_zero, x)-y) < mp.mpf('1e-55')

# One nonconstant radical, one constant radical, and an integer shift.
# A negative intercept is allowed on its actual positive/slit domain.
for x in (mp.mpf('1.4'), mp.mpc('1.4', '0.2')):
    def conic(z):
        y = mp.sqrt(z*z-1)
        return z*y-mp.log(z+y)

    source = mp.sqrt(4)*(x*x-1)/mp.sqrt(x*x-1)
    assert abs(mp.diff(conic, x)-source) < mp.mpf('1e-55')
print('Original-variable rational/conic forms: five checks, including a regular origin')

# A zero-intercept fractional factor carries its local phase into the
# coefficient. It does not uniformly become the same power of x on both
# sides of the real origin, and b itself can be on the complex cut.
for b, anchor in ((4, mp.mpf('0.6')), (4, mp.mpf('-0.6')),
                  (-4, mp.mpc('0.2', '0.6')), (-4, mp.mpc('0.2', '-0.6'))):
    slope = mp.sqrt(b*anchor**2)/anchor
    for j in (-2, -1, 0, 1):
        coefficient = b**(j+1)/slope
        def primitive(x):
            return coefficient*mp.log(x/anchor) if j == -1 else coefficient*x**(2*j+2)/(2*j+2)
        direction = 1+1j if isinstance(anchor, mp.mpc) else 1
        want = (b*anchor**2)**(mp.mpf('0.5')+j)
        assert abs(mp.diff(primitive, anchor, direction=direction)-want) < mp.mpf('1e-38')*(1+abs(want))
print('Zero intercept: real sign and complex phase normalization checks passed')

# x² cancels the zero-intercept pole, but the extended source retains |x|.
# The one-sided primitives have unrelated additive constants before gluing.
def joined(x):
    if x == 0:
        return mp.mpf(0)
    p = x**2/4 + x**4/8
    return (3-p)-3 if x < 0 else (7+p)-7


for x in (mp.mpf('-0.6'), mp.mpf(0), mp.mpf('0.6')):
    want = abs(x)*(1+x**2)/2
    assert abs(mp.diff(joined, x)-want) < mp.mpf('1e-38')
print('Zero intercept: joined primitive differentiates on both sides and at zero')

# Odd weights use t=x² first. A constant third radical leaves a conic,
# and a proportional pair leaves a linear radicand after square removal.
assert sp.expand((1+t)*(4+4*t)*(9-t) - (1+t)**2*4*(9-t)) == 0


def odd_conic(x):
    return mp.log(mp.sqrt(1+x*x)+mp.sqrt(4+x*x))/3


def odd_collision(x):
    z = mp.sqrt(10)
    return -mp.atanh(mp.sqrt(9-x*x)/z)/(2*z)


for x in (mp.mpf(0), mp.mpf('-0.6'), mp.mpc('0.6', '0.2')):
    root = mp.sqrt(1+x*x)
    assert abs(mp.diff(odd_conic, x)-x/(3*root*mp.sqrt(4+x*x))) < mp.mpf('1e-55')
    assert abs(mp.diff(odd_collision, x)-x/(root*mp.sqrt(4+4*x*x)*mp.sqrt(9-x*x))) < mp.mpf('1e-55')
print('Odd-weight B4: constant and proportional radical cases at real and complex points')
