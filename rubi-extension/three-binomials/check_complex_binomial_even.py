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

# Released zero-intercept collection: odd source weight -1 and radical
# order -1/2 at f*x² give residual weight -2. The remaining pole t=0
# is a branch pole. At imaginary anchors use the original phase of f*x².
for x0, f, m, roots in ((mp.mpc(0, '1.5'), -1, -1, (0, 1, 4)),
                         (mp.mpc(0, '-1.5'), -1, -1, (0, 1, 4)),
                         (mp.mpf('2.3'), 1, 1, (4, 1, 0)),
                         (mp.mpf('-2.3'), 1, 1, (4, 1, 0))):
    a, b, c = map(sp.Integer, roots)
    delta = b-a
    k = delta/(c-a)
    T = a+delta*u
    Q = u*(1-u)*(1-k*u)
    assert sp.expand(T*(T-1)*(T-4)-delta**2*(c-a)*Q) == 0
    assert not reduce_hermite(1/T, Q)[2]
    L = mp.sqrt(int(delta**2*(c-a)))

    def coordinate(x):
        return (x*x-int(a))/int(delta)

    def radical_product(x):
        return mp.sqrt(m*(x*x-1))*mp.sqrt(m*(x*x-4))

    ell, Z = legendre(1/T, k, coordinate(x0))
    sigma = L*Z(coordinate(x0))/(x0*radical_product(x0))
    scale = x0/mp.sqrt(f*x0*x0)
    check('collected zero-intercept cubic',
          lambda x: scale*int(delta)*sigma/(2*L)*ell(coordinate(x)),
          lambda x: 1/(x*mp.sqrt(f*x*x)*radical_product(x)), [x0])
print('Zero-intercept cubic: real signs and imaginary phases checked without Pi')

# Even source weight 2 and zero-intercept order -1/2 leave weight 1.
# With t=x² the remaining radicand is the conic (1+s*t)(4+s*t).
for x0, s in ((mp.mpf('1.2'), 1), (mp.mpf('-1.2'), 1),
              (mp.mpc(0, '1.2'), -1), (mp.mpc(0, '-1.2'), -1)):
    scale = x0/mp.sqrt(s*x0*x0)

    def roots(x):
        return mp.sqrt(1+s*x*x), mp.sqrt(4+s*x*x)

    def source(x):
        a, b = roots(x)
        return x*x/(mp.sqrt(s*x*x)*a*b)

    check('collected zero-intercept conic',
          lambda x: scale/s*mp.log(sum(roots(x))), source, [x0])
print('Zero-intercept conic: real signs and imaginary phases checked')

# The integer-order factor has a simple pole at t=1/2, distinct from
# the cubic branches. At t=1 the nearest branch 0 is incompatible.
a_joint, b_joint, c_joint = map(sp.Rational, (4, 0, '-1/4'))
d_joint = b_joint-a_joint
k_joint = d_joint/(c_joint-a_joint)
t_joint = a_joint+d_joint*u
u_joint = (1-a_joint)/d_joint
tau = (sp.S.Half-a_joint)/d_joint
Q_joint = u*(1-u)*(1-k_joint*u)
assert sp.expand(t_joint*(t_joint-c_joint)*(4-t_joint)-68*Q_joint) == 0
assert sp.S.Half/(sp.S.Half-1) == -1
assert 1-u_joint > 0 and 1-k_joint*u_joint > 0 and 1-u_joint/tau == sp.Rational(1, 7)
assert reduce_hermite(1/(t_joint-sp.S.Half), Q_joint)[2] == {(tau, 1): 1/d_joint}
L_joint = mp.sqrt(68)
ell, Z = legendre(1/(t_joint-sp.S.Half), k_joint, mp.mpf('0.75'))


def joint_root(x):
    return mp.sqrt(x*x+mp.mpf('0.25'))*mp.sqrt(4-x*x)


for x0 in (mp.mpf(1), mp.mpf(-1)):
    for sheet in (1, -1):
        sigma = L_joint*Z(mp.mpf('0.75'))/(x0*sheet*joint_root(x0))
        check('pole-compatible two-radical cubic',
              lambda x: -2*sigma/L_joint*ell(1-x*x/4),
              lambda x: 1/((x*x-mp.mpf('0.5'))*sheet*joint_root(x)), [x0])
print('Two-radical cubic: nearest branch rejected; four Pi derivative checks passed')
