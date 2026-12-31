#!/usr/bin/env python3
"""Check a fixed reciprocal/affine chart of a split quartic on both sheets."""
import mpmath as mp
import sympy as sp

from check_formulas import check, legendre, u

# Work 12791, specialized to U=x²-1, V=x²-4, W=9-x².
a, b, c = map(sp.Rational, ('1/9', '1/4', '1'))
d = b-a
k = d/(c-a)
v = a+d*u
R = sp.cancel((9-1/v)**2)
Q = u*(1-u)*(1-k*u)
x = sp.Symbol('x')
P = x*(x-1)*(x-4)*(9-x)
assert sp.cancel(v**4*P.subs(x, 1/v)-36*d**2*(c-a)*Q) == 0

mp.mp.dps = 65
aa, dd, cc = (mp.mpf(int(z.p))/int(z.q) for z in (a, d, c))
L = mp.sqrt(36*dd**2*(cc-aa))


def coord(t):
    return (1/t**2-aa)/dd


for x0, rot in ((mp.mpc('2.4', '0.1'), 1), (mp.mpc('-2.6', '0.2'), 1),
                (mp.mpc(0, '2.5'), -mp.j)):
    # The rotation changes the binomial slopes. The last point is a regular
    # source point with x² negative, so sqrt(t) itself is not a local chart.
    ell, Z = legendre(R, k, coord(rot*x0))
    for sheet in (1, -1):
        def Y(t):
            w = (rot*t)**2
            return sheet*mp.sqrt(w-1)*mp.sqrt(w-4)*mp.sqrt(9-w)

        z0 = rot*x0
        sigma = L*Z(coord(z0))*z0**3/Y(x0)
        assert abs(sigma**2-1) < mp.mpf('1e-60')
        check('fixed complex quartic chart',
              lambda t: -dd*sigma/(2*L*rot)*ell(coord(rot*t)),
              lambda t: (9-(rot*t)**2)**2/Y(t), [x0])


def cut_values(roots, t):
    a, b, c = (1/sp.Rational(r) for r in roots)
    u = (1/sp.Rational(t)-a)/(b-a)
    return 1-u, 1-(b-a)/(c-a)*u, sp.Rational(roots[0], t)


# At each point the source linear factors can be taken positive by choosing
# their slopes. Each row violates just one of the three fixed-chart tests.
for i, (roots, t) in enumerate((((9, 4, 1), 3), ((9, 1, 4), 3), ((-1, 2, 1), 4))):
    assert tuple(z > 0 for z in cut_values(roots, t)) == tuple(i != j for j in range(3))
print('Fixed complex quartic chart: exact transport, six derivative checks and three cut witnesses passed')
