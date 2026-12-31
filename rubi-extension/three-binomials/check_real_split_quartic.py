#!/usr/bin/env python3
"""Check reciprocal rational transport and the real quartic pullback."""
import mpmath as mp
import sympy as sp

from check_real_split_cubic import primitive

mp.mp.dps = 65
x, v = sp.symbols('x v')
s, a, b, c = -3, -1, 2, 6
old = s+1/v

# Check a moved center in the denominator and both possible degree balances.
# In the raised degree case the new pole at 0 must not cancel.
for degree in (2, 8):
    N = sp.Poly(2+3*x+x**degree, x)
    poles = [(s, 2), (4, 3)]
    H = sum(coef*(s*v+1)**j*v**(degree-j) for (j,), coef in N.terms())
    L = sp.prod((s-rho)**n for rho, n in poles if rho != s)
    E = sum(n for _, n in poles)
    transformed = H*v**E/(L*v**degree*sp.prod((v-1/sp.Integer(rho-s))**n
                                             for rho, n in poles if rho != s))
    source = N.as_expr()/sp.prod((x-rho)**n for rho, n in poles)
    assert sp.cancel(transformed-source.subs(x, old)) == 0
    denominator = sp.denom(sp.cancel(transformed))
    assert (denominator.subs(v, 0) == 0) == (degree > E)

A, B, C = 3, -2, 4
ap, bp, cp = (1/sp.Integer(r-s) for r in (c, b, a))
D = 2/(v-ap)**2
for q, points in [(2, (0, 10)), (-3, (-2, 3))]:
    P = q*(x-s)*(x-a)*(x-b)*(x-c)
    qp = q*(s-a)*(s-b)*(s-c)
    Q = qp*(v-ap)*(v-bp)*(v-cp)
    assert sp.cancel(v**4*P.subs(x, old)-Q) == 0
    # A branch pole and an old-infinity pole survive in the rational input.
    # Only the latter survives Hermite reduction into the elliptic terminal.
    coefficient = sp.diff(D, v)*Q + D*sp.diff(Q, v)/2 + A+B*v+C/v
    orig = sp.lambdify(x, sp.cancel(coefficient.subs(v, 1/(x-s))), 'mpmath')
    poly = sp.lambdify(x, P, 'mpmath')
    rational = sp.lambdify(v, D, 'mpmath')
    roots = tuple(mp.mpf(int(r.p))/int(r.q) for r in (ap, bp, cp))
    for t in map(mp.mpf, points):
        u = 1/(t-s)
        for sign in (-1, 1):
            y = sign*mp.sqrt(poly(t))
            F = primitive(roots, qp, u, u*u*y, A, B, [(mp.mpf(0), C)])

            def lifted(z):
                v = 1/(z-s)
                return -(rational(v)*v*v*sign*mp.sqrt(poly(z))+F(v))

            got = mp.diff(lifted, t)
            assert abs(got-orig(t)/y) < mp.mpf('1e-55'), (q, t, sign, got, orig(t)/y)
print('Real split quartic: two exact transport checks and eight derivative checks passed')
