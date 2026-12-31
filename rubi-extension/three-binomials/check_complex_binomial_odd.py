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

# The weight pole at t=0 collides with a cubic branch. It is removed
# algebraically, before any third-kind cut test. Here t=-u.
k_collision = sp.Rational(1, 4)
Q_collision = u*(1-u)*(1-k_collision*u)
assert sp.expand((-u)*(1-u)*(4-u)+4*Q_collision) == 0
H, affine, poles = reduce_hermite(-1/u, Q_collision)
assert sp.cancel(H-2/u) == 0 and affine.as_expr() == -u/4 and poles == {}
L_collision = mp.sqrt(-4)


def source_root_collision(x):
    return mp.sqrt(x*x)*mp.sqrt(1+x*x)*mp.sqrt(4+x*x)


for x0 in (mp.mpc('0.7', '0.1'), mp.mpc('-0.7', '0.1')):
    u0 = -x0*x0
    ell, Z = legendre(-1/u, k_collision, u0)
    for sheet in (1, -1):
        sigma = L_collision*Z(u0)/(sheet*source_root_collision(x0))
        check('complex odd-weight branch collision', lambda x: -sigma/(2*L_collision)*ell(-x*x),
              lambda x: 1/(x*sheet*source_root_collision(x)), [x0])

# On the earlier source with j=-1, x=i is regular, but no affine ordering
# clears the nonbranch pole cut. The zero branch A can be any of 1, 2, 4.
assert all((a+1) > 0 and -sp.Rational(1, a) < 0 for a in (1, 2, 4))
print('Complex odd cubic: branch collision removed before Pi; four derivative checks passed')

# At t=3 the ordering 1,2,4 puts 1-u on its cut. The nearest zero
# branch 2 works, even with a negative shift at branch 1 (no Pi term).
k_near = -sp.Rational(1, 2)
t_near = 2-u
Q_near = u*(1-u)*(1-k_near*u)
assert sp.expand((t_near-1)*(t_near-2)*(4-t_near)+2*Q_near) == 0
assert 1-(3-1)/(2-1) < 0
u_near = (3-2)/(1-2)
assert 1-u_near > 0 and 1-k_near*u_near > 0
assert reduce_hermite(1/(1-u), Q_near)[2] == {}
L_near = mp.sqrt(-2)
x_near = mp.sqrt(3)


def source_root_near(x):
    t = x*x
    return mp.sqrt(t-1)*mp.sqrt(t-2)*mp.sqrt(4-t)


ell, Z = legendre(1/(1-u), k_near, mp.mpf(-1))
for sheet in (1, -1):
    sigma = L_near*Z(-1)/(sheet*source_root_near(x_near))
    check('nearest affine complex cubic', lambda x: -sigma/(2*L_near)*ell(2-x*x),
          lambda x: x/((x*x-1)*sheet*source_root_near(x)), [x_near, -x_near])
print('Nearest affine chart: order changed to avoid the cut; four derivative checks passed')

# A nearest branch can fail the Pi test even when another affine ordering
# works. At t=1, A=-1/4 gives t/A=-4, whereas A=4 gives t/A=1/4.
a, b, c = map(sp.Rational, (4, '-1/4', -2))
d = b-a
k_joint = d/(c-a)
t_joint = a+d*u
u_joint = (1-a)/d
tau = -a/d
assert 1-1/b*0 == 1  # the pole is at t=0, not the evaluation point t=1
assert 1/b < 0 and 1-u_joint > 0 and 1-k_joint*u_joint > 0 and 1-u_joint/tau == sp.Rational(1, 4)
Q_joint = u*(1-u)*(1-k_joint*u)
scale_sq = -d*d*(c-a)
assert sp.expand((t_joint-b)*(t_joint-c)*(a-t_joint)-scale_sq*Q_joint) == 0
assert reduce_hermite(1/t_joint, Q_joint)[2] == {(tau, 1): 1/d}
L_joint = mp.sqrt(mp.mpf(str(scale_sq.p))/int(scale_sq.q))


def source_root_joint(x):
    t = x*x
    return mp.sqrt(t+mp.mpf('0.25'))*mp.sqrt(t+2)*mp.sqrt(4-t)


ell, Z = legendre(1/t_joint, k_joint, mp.mpf(12)/17)
for sheet in (1, -1):
    sigma = L_joint*Z(mp.mpf(12)/17)/(sheet*source_root_joint(mp.mpf(1)))
    check('pole-compatible affine complex cubic',
          lambda x: -mp.mpf(17)/4*sigma/(2*L_joint)*ell((4-x*x)*4/17),
          lambda x: 1/(x*sheet*source_root_joint(x)), [mp.mpf(1), mp.mpf(-1)])
print('Pole-compatible affine chart: nearest branch rejected; four Pi derivative checks passed')
