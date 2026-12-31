#!/usr/bin/env python3
"""Check the real split-cubic formulas on all four regular sign components."""
import mpmath as mp
import sympy as sp

mp.mp.dps = 60


def primitive(roots, q, x, Y, A, B, poles):
    a, b, c = roots
    if q < 0:
        reflected = primitive((-c, -b, -a), -q, -x, Y, A, -B,
                              [(-rho, -C) for rho, C in poles])
        return lambda t: -reflected(-t)
    k = (b-a)/(c-a)

    def L(u):
        return mp.sqrt(u)*mp.sqrt(1-u)*mp.sqrt(1-k*u)

    def ell(t, u):
        phi = mp.asin(mp.sqrt(u(t)))
        return mp.ellipf(phi, k), mp.ellipe(phi, k), phi

    if x < b:
        def u(t):
            return (t-a)/(b-a)

        S = L(u(x))/((1/(b-a))*Y)

        def bounded(t):
            F, E, phi = ell(t, u)
            linear = 2*(A+B*a)*F+2*B*(b-a)/k*(F-E)
            polar = sum((-2*C/u(rho))/(b-a)*mp.ellippi(1/u(rho), phi, k)
                        for rho, C in poles)
            return S*(linear+polar)

        return bounded

    def u(t):
        return (t-c)/(t-b)

    S = L(u(x))/(((c-b)/(x-b)**2)*Y)

    def unbounded(t):
        F, E, phi = ell(t, u)
        linear = 2*(A+B*b)*F+2*B*(c-b)/(1-k)*(L(u(t))/(1-u(t))-E+(1-k)*F)
        polar = sum(C*(-2*F-2*(1-u(rho))/u(rho)*mp.ellippi(1/u(rho), phi, k))/(rho-b)
                    for rho, C in poles)
        return S*(linear+polar)

    return unbounded


if __name__ == '__main__':
    # Form a source with a second-order branch pole and third-order nonbranch
    # pole as well as a linear remainder and two simple nonbranch poles.
    t = sp.Symbol('t')
    a, b, c = -2, 1, 4
    A, B = 3, -2
    poles = [(-10, 4), (10, -3)]
    D = 2/(t-a)**2 + 3/(t-10)**2
    for q, coords in [(2, (mp.mpf('0.2'), mp.mpf(5))), (-3, (mp.mpf(2), mp.mpf(-3)))]:
        P = q*(t-a)*(t-b)*(t-c)
        source = sp.cancel(sp.diff(D, t)*P + D*sp.diff(P, t)/2 + A+B*t
                           + sum(C/(t-rho) for rho, C in poles))
        src = sp.lambdify(t, source, 'mpmath')
        poly, boundary = (sp.lambdify(t, h, 'mpmath') for h in (P, D))
        for x in coords:
            for sign in (-1, 1):
                Y = sign*mp.sqrt(poly(x))
                F = primitive(tuple(map(mp.mpf, (a, b, c))), q, x, Y, A, B, poles)
                y = x+mp.mpf('0.1')
                Fy = primitive(tuple(map(mp.mpf, (a, b, c))), q, y, sign*mp.sqrt(poly(y)), A, B, poles)
                assert abs(Fy(x)-F(x)) < mp.mpf('1e-56')
                got = mp.diff(lambda z: boundary(z)*sign*mp.sqrt(poly(z))+Fy(z), x)
                assert abs(got-src(x)/Y) < mp.mpf('1e-52'), (q, x, sign, got, src(x)/Y)

    # A branch at t=0 is regular in x after the signed pullback t=x².
    # Use the same nonzero anchor t=1 on each side and opposite sheets.
    roots = tuple(map(mp.mpf, (-4, -1, 0)))
    right = primitive(roots, 1, mp.mpf(1), mp.sqrt(10), 1, 0, [])
    left = primitive(roots, 1, mp.mpf(1), -mp.sqrt(10), 1, 0, [])

    def joined(x):
        if x == 0:
            return mp.mpf(0)
        return (left if x < 0 else right)(x*x)/2

    for x in map(mp.mpf, ('-0.2', '0', '0.2')):
        expected = 1/mp.sqrt((x*x+1)*(x*x+4))
        assert abs(mp.diff(joined, x)-expected) < mp.mpf('1e-52')
    print('Real split cubic: fixed anchors on four components and both sheets; signed pullback at zero passed')
