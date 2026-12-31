#!/usr/bin/env python3
"""Differentiate representative formulas from plan.md, not stored answers.

Run with Python 3, mpmath and SymPy. SymPy is used for exact fixture arithmetic
and rational splitting only; the primitive constructors are implemented here.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import prod

import mpmath as mp
import sympy as sp

mp.mp.dps = 50
u = sp.Symbol('u')
counts = Counter()


def check(label, primitive, integrand, points):
    for x in points:
        step = 1 if not isinstance(x, mp.mpc) else mp.mpc(2, 1)
        actual = mp.diff(primitive, x, direction=step)
        expected = integrand(x)
        err = abs(actual - expected) / max(1, abs(expected))
        assert err < mp.mpf('1e-35'), (label, x, actual, expected, err)
        counts[label] += 1


def real(*points):
    return list(map(mp.mpf, points))


def complex_points(*points):
    return [mp.mpc(a, b) for a, b in points]


@lru_cache(maxsize=None)
def num(a):
    a, b = map(lambda x: mp.mpf(str(x.evalf(55))), sp.sympify(a).as_real_imag())
    return mp.mpc(a, b) if b else a


@lru_cache(maxsize=None)
def fn(f):
    return sp.lambdify(u, f, 'mpmath')


def split(f, complex_factors=False):
    """Exact partial fractions for fixtures with rational/Gaussian roots."""
    terms = sp.Add.make_args(sp.apart(sp.cancel(f), u, extension=sp.I)
                             if complex_factors or f.has(sp.I) else sp.apart(sp.cancel(f), u))
    pol, poles = 0, {}
    for term in terms:
        a, b = term.as_numer_denom()
        b = sp.Poly(b, u)
        j = b.degree()
        if j:
            z = -b.nth(j-1) / (j*b.LC())
            assert sp.expand(b.as_expr() - b.LC()*(u-z)**j) == 0
            poles[z, j] = sp.cancel(a/b.LC())
        else:
            pol += term
    return sp.Poly(pol, u), poles


@lru_cache(maxsize=None)
def reduce_hermite(R, Q):
    poly, poles = split(R)
    H = 0
    while True:
        target = next(((z, j, c) for (z, j), c in poles.items()
                       if j > 1 or Q.subs(u, z) == 0), None)
        if target:
            z, j, c = target
            if Q.subs(u, z) == 0:
                h, lead = (u-z)**(-j), (sp.S.Half-j)*Q.diff(u).subs(u, z)
            else:
                h, lead = (u-z)**(1-j), (1-j)*Q.subs(u, z)
        elif poly.degree() >= 2:
            n = poly.degree()
            c, h, lead = poly.LC(), u**(n-2), (n-sp.S.Half)*sp.Poly(Q, u).LC()
        else:
            return H, poly, poles
        H += c*h/lead
        p, ps = split(c*(Q*h.diff(u) + Q.diff(u)*h/2)/lead)
        poly -= p
        for key, coeff in ps.items():
            updated = sp.cancel(poles.get(key, 0) - coeff)
            if updated:
                poles[key] = updated
            else:
                del poles[key]
        counts['B2 recurrence steps'] += 1


def legendre(R, k, anchor, *, sheet=1, real_pv=False):
    Q = u*(1-u)*(1-k*u)
    H, pol, poles = reduce_hermite(R, Q)
    h, k = fn(H), num(k)
    a, b = num(pol.nth(0)), num(pol.nth(1))
    coeffs = [(num(z), num(c)) for (z, j), c in poles.items() if j == 1]
    def w(v):
        return mp.sqrt(anchor)*mp.sqrt(v/anchor) if anchor else mp.sqrt(v)
    def y(v):
        return sheet*w(v)*mp.sqrt(1-v)*mp.sqrt(1-k*v)
    sigma = 1/sheet

    def primitive(v):
        phi = mp.asin(w(v))
        F = mp.ellipf(phi, k) if a or b else 0
        E = mp.ellipe(phi, k) if b else 0
        def pi(z):
            value = mp.ellippi(1/z, phi, k)
            # The imaginary jump of the continued integral is constant on
            # each real pole component; OSR's real terminal uses its PV.
            return mp.re(value) if real_pv else value
        return (h(v)*y(v) + 2*sigma*(a*F + b*(F-E)/k
                                    - sum(c*pi(z)/z for z, c in coeffs)))
    return primitive, y


def rational(R, anchor, real_chart):
    poly, poles = split(R, complex_factors=True)
    def primitive(v):
        out = sum(num(c)*v**(j+1)/(j+1) for (j,), c in poly.terms())
        for (z, j), c in poles.items():
            z, c = num(z), num(c)
            if j > 1:
                value = c*(v-z)**(1-j)/(1-j)
                out += mp.re(value) if real_chart else value
            elif not real_chart:
                out += c*mp.log((v-z)/(anchor-z))
            elif not mp.im(z):
                out += c*mp.log(abs(v-z))
            elif mp.im(z) > 0:
                a, b = mp.re(z), mp.im(z)
                out += (mp.re(c)*mp.log((v-a)**2+b*b)
                        - 2*mp.im(c)*mp.atan((v-a)/b))
        return out
    return primitive


def normalizer(m, orders, L, x0):
    eps = [(2*p) % 2 for p in orders]
    eps_x = (m-1) % 2
    P0 = u**eps_x * prod(Li**int(e) for Li, e in zip(L, eps))
    R0 = u**((m-1+eps_x)//2) * prod(Li**int(p+e/2) for Li, p, e in zip(L, orders, eps))
    p0c, factors = sp.factor_list(P0, u)
    S = prod(f**(j//2) for f, j in factors)
    P = p0c * prod(f for f, j in factors if j % 2)
    R = sp.cancel(R0/(2*sp.sympify(S)))
    source = lambda x: x**m*prod(fn(Li)(x*x)**num(sp.Rational(p)) for Li, p in zip(L, orders))
    y0 = 2*x0*fn(R)(x0*x0)/source(x0)
    branch = y0/mp.sqrt(fn(P)(x0*x0))
    y = lambda x: branch*mp.sqrt(fn(P)(x*x))
    return R, P, y, source


def mobius(R, P, A, B, C, D):
    t = (A*u+B)/(C*u+D)
    return sp.cancel((A*D-B*C)*R.subs(u, t)), sp.cancel((C*u+D)**4*P.subs(u,t))


def ellipse_pipeline(m, orders, L, points, transform, k, kind):
    x0 = points[0]
    R, P, Y, integrand = normalizer(m, orders, L, x0)
    A, B, C, D = transform  # t as a function of u
    RR, Q = mobius(R, P, A, B, C, D)
    v = lambda x: (num(D)*x*x-num(B))/(num(A)-num(C)*x*x)
    V = lambda x: (num(C)*v(x)+num(D))**2*Y(x)
    scale2 = sp.cancel(Q/(u*(1-u)*(1-k*u)))
    assert u not in scale2.free_symbols
    f, y = legendre(RR, k, v(x0))
    scale = V(x0)/y(v(x0))
    assert abs(scale**2-num(scale2)) < mp.mpf('1e-40')
    check(kind, lambda x: f(v(x))/scale, integrand, points)


def b1_b4():
    # Degree 3 with roots 0,1,-1: use u=t. Integer pole has higher
    # order, two branch poles, and the weight contributes at zero.
    L = (1-u, 1+u, 2+u)
    orders = (Fraction(-3,2), Fraction(5,2), Fraction(-2))
    ellipse_pipeline(-4, orders, L, real('0.32','0.41','0.5'), (1,0,0,1), -1,
                     'B1/2/3 real two roots')
    ellipse_pipeline(-4, orders, L, real('-0.32','-0.41','-0.5'), (1,0,0,1), -1,
                     'B1/2/3 negative sheet')
    ellipse_pipeline(-4, orders, L, complex_points(('0.32','0.12'), ('0.41','0.07'), ('0.5','0.09')),
                     (1,0,0,1), -1, 'B1/2/3 complex two roots')
    ellipse_pipeline(2, orders, (u-1,1+u,2+u), real('1.2','1.31','1.44'),
                     (1,1,-1,1), -1, 'B3 real exterior sign chart')
    ellipse_pipeline(2, (Fraction(1,2),Fraction(-1,2),-1), (1-u, 1+sp.I*u, 2+u),
                     complex_points(('0.32','0.12'), ('0.41','0.07'), ('0.5','0.09')),
                     (1,0,0,1), -sp.I, 'B1/2/3 complex coefficients')
    # Four branch values 0,1,2,3, map 0,1,2,3 to 0,1,4,∞.
    L = (1-u, 2-u, 3-u)
    orders = (Fraction(3,2), Fraction(1,2), Fraction(-5,2))
    ellipse_pipeline(8, orders, L, real('0.32','0.46','0.62'), (3,0,1,2), sp.Rational(1,4),
                     'B1/2/3 real four branches')
    ellipse_pipeline(8, orders, L, complex_points(('0.32','0.11'), ('0.46','-0.08'), ('0.62','0.14')),
                     (3,0,1,2), sp.Rational(1,4), 'B1/2/3 complex four branches')
    # A triple-root product can have a simple-pole residue over old infinity.
    for points in (real('0.32','0.46','0.62'),
                   complex_points(('0.32','0.11'), ('0.46','-0.08'), ('0.62','0.14'))):
        ellipse_pipeline(0, (Fraction(1,2),)*3, L, points, (3,0,1,2), sp.Rational(1,4),
                         'B3 three-root product/infinity pole')
    # Exact reciprocal version of the same quartic transform (before reorder).
    R, P, Y, _ = normalizer(8, orders, L, mp.mpf('0.4'))
    RR, Q = mobius(R, P, 3, 1, 1, 0)
    f, p = fn(RR), fn(P)
    for points in (real('-0.40','-0.42','-0.48'), complex_points(('-0.4','0.05'), ('-0.42','0.1'), ('-0.48','-0.02'))):
        y = lambda v: v*v*mp.sqrt(p(3+1/v))
        tprim = lambda t: mp.quad(lambda w: fn(R)(w)/mp.sqrt(p(w)), [mp.mpf('.5'), t])
        check('B2 reciprocal Jacobian', lambda v: tprim(3+1/v), lambda v: f(v)/y(v), points)
        assert sp.Poly(Q,u).degree() == 3
    for points in (real('0.42','0.51','0.58'), complex_points(('0.42','0.04'), ('0.51','0.07'), ('0.58','0.02'))):
        r, p, y, source = normalizer(0, (Fraction(3,2), -2, -3), (1+u, 4+3*u, 9+5*u),points[0])
        # Real/complex t0=0, y0=0, P=t(t+1), chart t=1/(v²−1).
        assert p == u*(1+u)
        t = 1/(u*u-1)
        # Y=v*t. Select the branch by the original pullback, not sqrt(t²).
        v = lambda x: y(x)/(x*x)
        rr = sp.cancel(r.subs(u,t)*t.diff(u)/(u*t))
        f = rational(rr, v(points[0]), not isinstance(points[0], mp.mpc))
        check('B4 conic terminal', lambda x: f(v(x)), source, points)
    # Degenerate P, with all three slopes nonzero and proportional factors.
    r, p, y, source = normalizer(3, (Fraction(1,2), Fraction(-3,2), -2), (1+u,2+2*u,3+u),mp.mpf('.4'))
    assert sp.degree(p,u)==0
    for points in (real('0.36','0.44','0.5'), complex_points(('0.36','0.08'), ('0.44','0.02'), ('0.5','0.03'))):
        f = rational(r, points[0]**2, isinstance(points[0],mp.mpf))
        check('B1/B4 coincidence', lambda x: f(x*x)/y(x), source, points)
    # Degree one, affine line through a finite evaluation-independent point.
    t = 2*u+u*u
    for points in (real('0.2','0.3','0.4'), complex_points(('0.2','0.04'), ('0.3','0.05'), ('0.4','0.06'))):
        f = rational(sp.cancel(t.diff(u)/((1+t)*(1+u))), points[0], isinstance(points[0],mp.mpf))
        check('B4 degree one', lambda x: f(mp.sqrt(1+x)-1), lambda x: (1+x)**(-mp.mpf('1.5')), points)
    check('B4 conjugate log pair', rational((2*u+3)/(1+u*u), 0, True), fn((2*u+3)/(1+u*u)), real('-0.3','0.1','0.8'))


def b3_kernels_and_translation():
    for k, points, pv in [(sp.Rational(1,2), real('.15','.25','.33'), False),
                          (-2, real('.52','.61','.7'), True),
                          (sp.Rational(3,2), real('.14','.24','.31'), False),
                          (1+sp.I, complex_points(('.15','.05'),('.22','.07'),('.3','.04')), False),
                          (-2, complex_points(('-.21','0'),('-.23','0'),('-.27','0')), False)]:
        # All three kernel columns, with a negative-u local complex chart.
        for R in (sp.S.One, u, 1/(u-sp.Rational(2,5)), u**3):
            f, y = legendre(R, k, points[0], real_pv=pv)
            check('B3 Legendre kernels/PV', f, lambda v: fn(R)(v)/y(v), points)
    # At the source branch t=0, the amplitude sqrt(u) is signed in x.
    k = mp.mpf('0.4')
    for points in (real('-.3','0','.3'), complex_points(('-.3','0'),('0','0'),('.2','.1'))):
        check('B3 signed branch at zero', lambda x: 2*mp.ellipf(mp.asin(x),k),
              lambda x: 2/(mp.sqrt(1-x*x)*mp.sqrt(1-k*x*x)), points)
    # Two real pieces are glued without extending an original pole.
    check('B1 real pure monomial zero', lambda x: x*abs(x)/2, abs,
          real('-.6','-.2','0','.2','.6'))
    # Monic curve Y²=T(T−1)(T−3); Q=(4,sqrt(12)). Translate, invert, and
    # reconstruct a pulled-back coefficient via even and odd parts.
    P = lambda T: T*(T-1)*(T-3)
    d = mp.sqrt(12)
    def translate(T,Y,sign):
        s = (Y-sign*d)/(T-4)
        U = s*s-T
        return U, -Y+s*(T-U)
    for points in (real('0.32','0.41','0.52'), complex_points(('0.32','0.12'),('0.41','0.15'),('0.52','0.18'))):
        for T in points:
            Y = mp.sqrt(P(T))
            v, y = translate(T,Y,1)
            tv, yv = translate(v,y,-1)
            assert max(abs(tv-T),abs(yv-Y),abs(y*y-P(v))) < mp.mpf('1e-43')
            Hplus  = translate(v,y,-1)[0]**2
            Hminus = translate(v,-y,-1)[0]**2
            check('B3 translation split/Jacobian', lambda t: translate(t,mp.sqrt(P(t)),1)[0],
                  lambda _: y/Y, [T])
            rebuilt = (Hplus+Hminus)/2/y+(Hplus-Hminus)/(2*y)
            assert abs(rebuilt*y/Y-T*T/Y) < mp.mpf('1e-43')
            def split_weight(q):
                yy = y*mp.sqrt(P(q)/P(v))
                hp = translate(q,yy,-1)[0]**2
                hm = translate(q,-yy,-1)[0]**2
                return (hp+hm)/(2*yy)+(hp-hm)/(2*yy)
            def translated_primitive(t):
                q = translate(t,mp.sqrt(P(t)),1)[0]
                return mp.quad(split_weight, [v+mp.mpf('.0001'),q])
            check('B3 translated primitive', translated_primitive, lambda t: t*t/mp.sqrt(P(t)), [T])


def b5():
    for g,m,near,far in [(mp.mpf(2),mp.sqrt(2),real('.2','.3','.6'),real('1.4','1.55','2.0')),
                         (mp.mpf(-2),mp.sqrt(2),real('-.2','-.3','-.6'),real('-1.4','-1.55','-2.0')),
                         (mp.mpc(2,1),mp.mpc('1.25','.17'),complex_points(('.2','.03'),('.3','.08'),('.6','.03')),
                          complex_points(('1.4','.1'),('1.55','.07'),('2','.04')))]:
        a = (m+1)/2
        for j in (-2,0,2):
            check('B5 monomial terms', lambda x: x*(g*x)**m*(x*x)**j/(m+2*j+1),
                  lambda x: (g*x)**m*(x*x)**j, near)
        for j in (1,2,3):
            r=mp.mpf(1)
            src = lambda x: (g*x)**m/(x*x-r)**j
            check('B5 2F1 interior', lambda x: x*(g*x)**m*(-r)**(-j)*mp.hyp2f1(j,a,1+a,x*x/r)/(m+1), src, near)
            check('B5 2F1 reciprocal', lambda x: x*(g*x)**m*(x*x)**(-j)*mp.hyp2f1(j,j-a,1+j-a,r/(x*x))/(m+1-2*j), src, far)
    for points in (real('.21','.33','.47'), complex_points(('.21','.07'),('.33','.09'),('.47','.12'))):
        g=mp.mpf(2)
        for h,d in ((2,3),(-1,2)):
            m=mp.mpf(h)/d
            def v(x): return (g*x)**(mp.mpf(1)/d)
            def rational_weight(w): return d/g*w**(h+d-1)/(1+w**(2*d)/g**2)**2
            check('B5 rational-order chart', lambda x: mp.quad(rational_weight,[v(points[0]),v(x)]),
                  lambda x: (g*x)**m/(1+x*x)**2, points)


if __name__ == '__main__':
    b1_b4()
    b3_kernels_and_translation()
    b5()
    for label, count in sorted(counts.items()):
        print(f'{count:3}  {label}')
    print(f'{sum(counts.values())-counts["B2 recurrence steps"]} derivative comparisons passed')
