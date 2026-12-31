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

# At x=±i, all three original bases 1-x²,4-x²,9-x² are positive.
# Every ordering fails the old third-kind cut, but the two coefficients
# below have no pole at reciprocal zero, so that test is not needed.
t = sp.Symbol('t')
P = t*(1-t)*(4-t)*(9-t)
assert sp.cancel(v**4*P.subs(t, 1/v)-36*d**2*(c-a)*Q) == 0
for old, integrand_factor in ((sp.Integer(1), lambda x: 1),
                              ((1-t)/(t*(4-t)), lambda x: (1-x*x)/(x*x*(4-x*x)))):
    coefficient = sp.cancel(old.subs(t, 1/v))
    assert sp.denom(coefficient).subs(u, -a/d) != 0
    for x0 in (mp.j, -mp.j):
        assert all(cut_values(roots, -1)[2] < 0 for roots in ((1, 4, 9), (4, 9, 1), (9, 1, 4)))
        ell, sheet_root = legendre(coefficient, k, coord(x0))

        def radicals(x):
            w = x*x
            return mp.sqrt(1-w)*mp.sqrt(4-w)*mp.sqrt(9-w)

        sigma = L*sheet_root(coord(x0))*x0**3/radicals(x0)
        assert abs(sigma**2-1) < mp.mpf('1e-60')
        check('complex quartic without an infinity pole',
              lambda x: -dd*sigma/(2*L)*ell(coord(x)),
              lambda x: integrand_factor(x)/radicals(x), [x0])
print('Complex quartic without an infinity pole: cancelled transport and four F/E checks passed')

# Keep the reciprocal substitution 1/x² fixed. At x²=1 the nearest
# reciprocal branch -1/4 fails the pole test; the branch 4 passes it.
a_joint, b_joint, c_joint = map(sp.Rational, (4, 8, '-1/4'))
d_joint = b_joint-a_joint
k_joint = d_joint/(c_joint-a_joint)
v_joint = a_joint+d_joint*u
Q_joint = u*(1-u)*(1-k_joint*u)
P_joint = x*(x+4)*(x-sp.Rational(1, 4))*(x-sp.Rational(1, 8))
scale_joint = sp.Rational(1, 8)*d_joint**2*(c_joint-a_joint)
assert sp.cancel(v_joint**4*P_joint.subs(x, 1/v_joint)-scale_joint*Q_joint) == 0
assert 1/c_joint < 0 and all(z > 0 for z in cut_values(('1/4', '1/8', -4), 1))
L_joint = mp.sqrt(mp.mpf(int(scale_joint.p))/int(scale_joint.q))
ell, Z = legendre(1/v_joint, k_joint, mp.mpf('-0.75'))


def joint_source(t):
    return mp.sqrt(t*t+4)*mp.sqrt(t*t-mp.mpf('0.25'))*mp.sqrt(t*t-mp.mpf('0.125'))


for z in (mp.mpf(1), mp.mpf(-1)):
    for sheet in (1, -1):
        sigma = L_joint*Z(mp.mpf('-0.75'))*z**3/(sheet*joint_source(z))
        check('pole-compatible reciprocal cubic',
              lambda t: -2*sigma/L_joint*ell((1/t**2-4)/4),
              lambda t: t*t/(sheet*joint_source(t)), [z])
print('Pole-compatible reciprocal cubic: nearest branch rejected; four Pi derivative checks passed')
