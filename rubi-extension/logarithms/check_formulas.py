#!/usr/bin/env python3
"""Derivative smoke checks for plan.md. Requires mpmath; no corpus dependency."""
from collections import Counter
from functools import lru_cache

import mpmath as mp

mp.mp.dps = 65
D = mp.mpf
I = mp.j
counts = Counter()


def check(tag, F, integrand, x, *, complex_direction=False):
    # Check both directions in C; use one real direction for a cut-boundary restriction.
    h = D('1e-36') if tag == 'Q0 real double zero' and x == 0 else D('1e-19')
    want = integrand(x)
    for step in (h, I*h) if complex_direction else (h,):
        got = (F(x+step)-F(x-step))/(2*step)
        if not abs(got-want) < D('1e-31')*(1+abs(want)):
            raise AssertionError((tag, x, step, mp.nstr(got, 45), mp.nstr(want, 45)))
        counts[tag] += 1


def ell(t, t0, a=0):
    return mp.log((t-a)/(t0-a))


def slit(z, endpoint):
    return mp.im(z) == 0 and mp.re(z) >= endpoint


def H(a, b, t0):
    if a == b:
        return lambda t: ell(t, t0, a)**2/2
    z = lambda t: (t-a)/(b-a)
    z0 = z(t0)
    if slit(z0, 1):
        G = lambda w: mp.polylog(2, 1/w)+mp.log(w)**2/2
        gamma = mp.log(1-1/z0)+mp.log(z0)
    else:
        G = lambda w: -mp.polylog(2, w)
        gamma = mp.log(1-z0)
    g0 = G(z0)
    return lambda t: G(z(t))-g0-gamma*ell(t, t0, a)


def powers(*pairs):
    result = {}
    for a, n in pairs:
        result[a] = result.get(a, 0)+n
    return tuple((a, n) for a, n in result.items() if n)


@lru_cache(None)
def partial(exps):
    """Partial fractions of product (t-a)^n, ascending local Taylor coefficients."""
    terms = []
    degree = sum(n for _, n in exps)
    if degree >= 0:
        coef = mp.taylor(lambda y: mp.fprod((1-a*y)**n for a, n in exps), 0, degree)
        terms.extend((0, degree-j, c) for j, c in enumerate(coef) if c)
    for a, n in exps:
        if n < 0:
            coef = mp.taylor(lambda t: mp.fprod((t-b)**k for b, k in exps if b != a), a, -n-1)
            terms.extend((a, n+j, c) for j, c in enumerate(coef) if c)
    return tuple(terms)


def rational(coeff, exps, t0):
    terms = partial(exps)
    return lambda t: coeff*mp.fsum(c*(ell(t, t0, a) if n == -1 else (t-a)**(n+1)/(n+1))
                                  for a, n, c in terms)


def kernel(coeff, exps, letters, L0, t0):
    """K, with individual V terms and products V L' decomposed separately."""
    alg, rem, simple = [], [], []
    for a, n, c in partial(exps):
        if n == -1:
            simple.append((a, c, [(lam, H(a, b, t0)) for b, lam in letters if lam]))
        else:
            alg.append((a, n+1, c/(n+1)))
            for b, lam in letters:
                if lam:
                    rem.append(rational(c*lam/(n+1), powers((a, n+1), (b, -1)), t0))

    def primitive(t, Lt):
        V = mp.fsum(c*(t-a)**n for a, n, c in alg)
        return coeff*(V*Lt-mp.fsum(B(t) for B in rem) + mp.fsum(
            c*(L0*ell(t, t0, a)+mp.fsum(lam*K(t) for lam, K in ks))
            for a, c, ks in simple))
    return primitive


def quad(f, g, a, b, c, d, p, x0):
    beta = b*p
    Q = lambda x: f+g*x*x
    s = lambda x: mp.sqrt(Q(x))
    L = lambda x: a+b*mp.log(c*mp.power(d*Q(x), p))
    rt, v = mp.sqrt(f), mp.sqrt(g)
    t = lambda x: (s(x)+v*x)/rt

    def chart(m, k):
        if k % 2 == 0:
            root = mp.sqrt(-f/g)
            return (g**(k//2), powers((0, m), (root, k//2), (-root, k//2)),
                    ((root, beta), (-root, beta)), x0, lambda x: x)
        return ((rt/(2*v))**m*(rt/2)**(k+1)/v,
                powers((0, -m-k-2), (1, m), (-1, m), (I, k+1), (-I, k+1)),
                ((I, 2*beta), (-I, 2*beta), (0, -2*beta)), t(x0), t)

    @lru_cache(None)
    def J(m, k):
        coeff, exps, _, t0, change = chart(m, k)
        F = rational(coeff, exps, t0)
        return lambda x: F(change(x))

    def weighted_base(m, k):
        coeff, exps, letters, t0, change = chart(m, k)
        F = kernel(coeff, exps, letters, L(x0), t0)
        return lambda x: F(change(x), L(x))

    @lru_cache(None)
    def F(m, k):
        if k % 2 == 0:
            return weighted_base(m, k)
        if m >= 2 and m+k+1 != 0:
            j = m-1
            small, bare = F(m-2, k), J(m, k)
            return lambda x: (x**j*s(x)**(k+2)*L(x)-2*beta*g*bare(x)-j*f*small(x))/((j+k+2)*g)
        if m <= -2:
            j = m+1
            small, bare = F(m+2, k), J(m+2, k)
            return lambda x: (x**j*s(x)**(k+2)*L(x)-2*beta*g*bare(x)-(j+k+2)*g*small(x))/(j*f)
        if m == 1:
            return lambda x: s(x)**(k+2)*(L(x)-2*beta/(k+2))/(g*(k+2))
        if m in (0, -1) and k != -1:
            h = k if k > 0 else k+2
            hi, lo = J(m, h), J(m, h-2)
            boundary = lambda x: x**(m+1)*s(x)**h*L(x)-2*beta*(hi(x)-f*lo(x))
            if k > 0:
                child = F(m, k-2)
                return lambda x: (boundary(x)+h*f*child(x))/(m+h+1)
            child = F(m, k+2)
            return lambda x: ((m+h+1)*child(x)-boundary(x))/(h*f)
        return weighted_base(m, k)

    return Q, s, L, t, F, J


def main_quadratic():
    # Every monomial order in work, additional root orders, and a Q1 resonance.
    real_sets = [(D(4), D('1.7'), D('1.3'), D('1.4'), D('.6')),
                 (D(4), D('-1.7'), D('1.3'), D('-1.4'), D(2)),
                 (D(-2), D(3), D('1.3'), D('1.4'), D('-1.7'))]
    cx_sets = [(D(4), D(-2), 1+I/5, -1+I/3, D('.7')+I/7),
               (D(-1), D(-1), 1-I/6, D(1), D(1)),
               (D(-1), D(-1), 1-I/6, D(-1), D(1)),
               (D(1), D(1), 1+I/6, D(-1), D(1))]
    for complex_case, cases in ((False, real_sets), (True, cx_sets)):
        for case_idx, (f, g, c, d, p) in enumerate(cases):
            xs = [D('1.1'), D('-1.2'), D('1.37')]
            if complex_case:
                xs = [x+i*I for x, i in zip(xs, [D('.2'), D('.16'), D('-.14')])]
            if case_idx:
                xs = xs[:2] if case_idx == 1 else xs[1:]
            for x0 in xs:
                Q, s, L, t, F, _ = quad(f, g, D('.3'), D('1.2'), c, d, p, x0)
                for m, k in ([(m, -1) for m in (-8,-6,-5,-4,-3,-2,-1,0,1,2,3,5,7)] +
                             [(3,-4),(4,-5),(-3,3),(0,3),(-1,1),(0,-5),(-1,-3),(1,3)]):
                    out = F(m, k)
                    if not complex_case:
                        F_real = lambda x: mp.re(out(x))
                        out_for_test = F_real
                    else:
                        out_for_test = out
                    check('Q1–Q4/K', out_for_test,
                          lambda x: x**m*(s(x)**k if k % 2 else Q(x)**(k//2))*L(x),
                          x0, complex_direction=complex_case)
                v, r = mp.sqrt(g), mp.sqrt(f)
                check('Euler/log angle', lambda x: ell(t(x), t(x0))/v, lambda x: 1/s(x),
                      x0, complex_direction=complex_case)
                atarg = s(x0)/r
                at = (lambda x: r/s(x)) if mp.im(atarg) == 0 and abs(atarg) >= 1 else (lambda x: s(x)/r)
                check('atanh angle', lambda x: -mp.atanh(at(x))/r, lambda x: 1/(x*s(x)),
                      x0, complex_direction=complex_case)
                if not complex_case and f > 0:
                    if g > 0:
                        arc = lambda x: mp.asinh(v*x/r)/v
                    else:
                        arc = lambda x: mp.asin(mp.sqrt(-g)*x/r)/mp.sqrt(-g)
                    check('asinh/asin angle', arc, lambda x: 1/s(x), x0)

    for x0 in map(D, ('-.4','0','.51')):
        Q, _, L, _, F, _ = quad(D(-4), D(1), 1, 1, D(1), D(-1), D('.4'), x0)
        for k in (-4,2):
            G = F(2,k)
            check('even order, negative quadratic', lambda x: mp.re(G(x)),
                  lambda x: x*x*Q(x)**(k//2)*L(x), x0)

    for root_sign, log_sign in ((1,1),(1,-1),(-1,1),(-1,-1)):
        for x0 in map(D, ('-.6','0','.65')):
            Q, s, L, _, F, _ = quad(D(root_sign), D(root_sign), 0, 1, D(1),
                                      D(log_sign*root_sign), D(1), x0)
            check('real-axis principal values', F(0,-1), lambda x: L(x)/s(x), x0)
    for x0 in (D(0), mp.mpc(0)):
        Q, s, L, _, F, _ = quad(D(4), D(2), 0, 1, D(1), D(1), D('0.7'), x0)
        for m in (0,1,2,3):
            check('regular at zero', F(m,-1), lambda x: x**m*L(x)/s(x), x0,
                  complex_direction=isinstance(x0, mp.mpc))


def closed_quadratic_bases():
    for complex_case, f, g, xs in (
        (False, D(4), D(3), ('-.3', '.27', '1.2')),
        (False, D(4), D(-3), ('-.3', '.27', '.8')),
        (True, D(4), D(-3), ('.3', '.47', '.8')),
        (True, D(-1), D(-1), ('.3', '.47', '.8')),
    ):
        beta = D('.3')*D('1.4')
        for x0 in map(D, xs):
            if complex_case:
                x0 += I/8
            d = 1+I/5 if complex_case else D(1)
            _, s, L, _, _, _ = quad(f, g, D('.2'), D('.3'), D(1), d, D('1.4'), x0)
            r, v = mp.sqrt(f), mp.sqrt(g)
            if complex_case or g > 0:
                if complex_case:
                    if slit(-((s(x0)-v*x0)/r)**2, 1):
                        v = -v
                    t0 = (s(x0)+v*x0)/r
                    if mp.im(t0) == 0 and t0 < 0:
                        r = -r
                    A = lambda x: mp.log((s(x)+v*x)/r)
                    Z = lambda x: -((s(x)-v*x)/r)**2
                else:
                    A = lambda x: mp.asinh(v*x/r)
                    Z = lambda x: -mp.exp(-2*A(x))
                F = lambda x: (A(x)*(L(x)-2*beta*mp.log(1-Z(x)))-beta*A(x)**2
                               +beta*mp.polylog(2,Z(x)))/v
                check('Q4 closed even base', F, lambda x: L(x)/s(x), x0,
                      complex_direction=complex_case)
            y0 = s(x0)/r
            if mp.im(y0) == 0 and y0 < 0:
                r = -r
                y0 = -y0
            Y = lambda x: s(x)/r
            at = (lambda x: mp.atanh(1/Y(x))) if mp.im(y0) == 0 and abs(y0) > 1 else (lambda x: mp.atanh(Y(x)))
            F = lambda x: (-(L(x)-2*beta*mp.log(Y(x)))*at(x)-beta*(mp.polylog(2,1-Y(x))
                           +mp.log(Y(x))*mp.log(1+Y(x))+mp.polylog(2,-Y(x))))/r
            check('Q4 closed reciprocal base', F, lambda x: L(x)/(x*s(x)), x0,
                  complex_direction=complex_case)

    for g, x0 in ((D(9), D('-1.4')), (D(9), D('-.8')), (D(9), D('.8')),
                  (D(9), D('1.3')), (D(9), D('-1.1')+I/7),
                  (D(-9), D('.3')+I/2), (D(-9), D('-.5')-I/7)):
        cc = bool(mp.im(x0))
        d = 1+I/5 if cc else D(1)
        _, s, L, _, _, _ = quad(D(-4), g, D('.2'), D('.3'), D(1), d, D('1.4'), x0)
        A = lambda x: mp.asinh(s(x)/2)
        Z = lambda x: mp.exp(-2*A(x))
        F = lambda x: x/mp.sqrt(g*x*x)*(A(x)*(L(x)-2*beta*mp.log(1-Z(x)))-beta*A(x)**2
                                        +beta*mp.polylog(2,Z(x)))
        check('Q4 written exterior base', F, lambda x: L(x)/s(x), x0, complex_direction=cc)
        if cc:
            r = 2*I
            Y = lambda x: s(x)/r
            G = lambda x: (-(L(x)-2*beta*mp.log(Y(x)))*mp.atanh(Y(x))-beta*(mp.polylog(2,1-Y(x))
                           +mp.log(Y(x))*mp.log(1+Y(x))+mp.polylog(2,-Y(x))))/r
            check('Q4 exterior reciprocal', G, lambda x: L(x)/(x*s(x)), x0, complex_direction=True)
    for x0 in (D('.4'), D('.7'), D('.5')+I/8):
        Q, _, L, _, _, _ = quad(D(4), D(3), D('.2'), D('.3'), D(1), D(1), D('1.4'), x0)
        check('Q3 pole exponent', lambda x: L(x)**2/(12*beta), lambda x: x*L(x)/Q(x),
              x0, complex_direction=bool(mp.im(x0)))

    for t0 in (D('1.2'), D(2), D('3.1')):
        check('K reciprocal on direct slit', H(D(0), D(1), t0),
              lambda t: ell(t, t0, D(1))/t, t0, complex_direction=True)
        # Check away from the anchor too; the derivative at the anchor is zero.
        check('K reciprocal near anchor', H(D(0), D(1), t0),
              lambda t: ell(t, t0, D(1))/t, t0+D('.02'), complex_direction=True)


def degenerate():
    for x0 in map(D, ('-.35','0','.43')):
        for m, k in ((0,1),(1,3),(2,1)):
            C = mp.log(2)*mp.sqrt(3)**k
            check('Q0 real double zero', lambda x: C*x**(m+1)*abs(x)**k/(m+k+1),
                  lambda x: C*x**m*abs(x)**k, x0)
    for x0 in (D('.7'), D('-1.3'), D('1.6'), D('1.1')+I/4, -D('.8')+I/8):
        cc = bool(mp.im(x0))
        for m in (-1, 0, 3):
            K = mp.log(-2)/mp.sqrt(-3) if cc else mp.log(2)/mp.sqrt(3)
            F = (lambda x: K*ell(x,x0)) if m == -1 else (lambda x: K*x**(m+1)/(m+1))
            check('Q0 constant quadratic', F, lambda x: K*x**m, x0, complex_direction=cc)
        for m, k in ((2,-1),(0,-1),(-4,3),(0,2)):
            for p in (D('.7'), D(0)):
                Q = lambda x: 3*x*x
                L = lambda x: 1+2*mp.log(mp.power(2*Q(x),p))
                C, n, beta = mp.sqrt(Q(x0))**k/x0**k, m+k, 2*p
                if n != -1:
                    F = lambda x: C*x**(n+1)*(L(x)-2*beta/(n+1))/(n+1)
                else:
                    F = lambda x: C*(L(x0)*ell(x,x0)+beta*ell(x,x0)**2)
                check('Q0 monomial quadratic', F, lambda x: x**m*mp.sqrt(Q(x))**k*L(x),
                      x0, complex_direction=cc)
                if n != -1:
                    G = lambda x: x**(m+1)*mp.power(Q(x),D(k)/2)*(L(x)-2*beta/(n+1))/(n+1)
                elif beta != 0:
                    G = lambda x: x**(m+1)*mp.power(Q(x),D(k)/2)*L(x)**2/(4*beta)
                else:
                    continue
                check('Q0 written homogeneous rules', G,
                      lambda x: x**m*mp.power(Q(x),D(k)/2)*L(x), x0, complex_direction=cc)



def other():
    for t0 in (D('.35'), D('2.3'), D('3.6'), D('1.1')+I/3, -D('.8')+I/7):
        for a, b in ((0,1),(0,0),(1,-1)):
            check('K pole pair', H(a,b,t0), lambda t: ell(t,t0,b)/(t-a), t0,
                  complex_direction=bool(mp.im(t0)))
    for x0 in (D('.3'), D('.7'), D('1.15'), D('.8')+I/6, D('1.3')-I/8):
        for flip in (False,True):
            # a,b,c,d chosen so the argument of the matched log is in (0,1) over R.
            a,b,c,d = (2,1,1,D('.3')) if flip else (1,D('.3'),2,1)
            delta = b*c-a*d
            A, B = lambda x: a+b*x, lambda x: c+d*x
            w = (lambda x: B(x)/A(x)) if flip else (lambda x: A(x)/B(x))
            F = lambda x: (1 if flip else -1)*mp.log(1-w(x))/(delta*mp.log(w(x)))

            def source(x):
                u = A(x)/B(x)
                if flip:
                    return -1/(A(x)*(A(x)-B(x))*mp.log(u))+mp.log(1-1/u)/(A(x)*B(x)*mp.log(u)**2)
                return 1/(B(x)*(B(x)-A(x))*mp.log(u))+mp.log(1-u)/(A(x)*B(x)*mp.log(u)**2)
            check('M quotient', F, source, x0, complex_direction=bool(mp.im(x0)))
        # Stationary quotient: the two work forms may be different constants.
        for scale in (D('.4'), D('2.5')):
            A, B = lambda x: scale*(2+x), lambda x: 2+x
            if scale < 1:
                source = lambda x: 1/(B(x)*(B(x)-A(x))*mp.log(scale))+mp.log(1-scale)/(A(x)*B(x)*mp.log(scale)**2)
            else:
                source = lambda x: -1/(A(x)*(A(x)-B(x))*mp.log(scale))+mp.log(1-1/scale)/(A(x)*B(x)*mp.log(scale)**2)
            check('M stationary', lambda x: -(2+x0)**2*source(x0)/(2+x), source, x0,
                  complex_direction=bool(mp.im(x0)))
            fixed = source(D(0))
            check('M stationary constant denominator', lambda x: x*fixed, lambda _: fixed, x0,
                  complex_direction=bool(mp.im(x0)))
        for d,e in ((D(2),D('.7')),(D(0),D('.7')),(D(2),D(0))):
            p, b = D('.75'), D('1.1')
            u = lambda x: mp.power(x, D(1)/3)
            t0 = u(x0)
            L = lambda t: D('.2')+b*mp.log(mp.power(d+e/t,p))
            if e == 0:
                res = lambda t, Lt: 0
            elif d == 0:
                res = kernel(-2*b*p/3, powers((0,8)), ((0,-b*p),), L(t0), t0)
            else:
                A = -e/d
                # 2 V L' = (2 b p A/3) t^8/(t-A).
                res = kernel(2*b*p*A/3, powers((0,8),(A,-1)), ((0,-b*p),(A,b*p)), L(t0), t0)
            F = lambda x: u(x)**9*L(u(x))**2/3-res(u(x), L(u(x)))
            check('C cube-root log square', F, lambda x: x*x*L(u(x))**2, x0,
                  complex_direction=bool(mp.im(x0)))
    for x0 in map(D, ('-.3','-.7','-1.1')):
        u = lambda x: -mp.power(-x, D(1)/3)
        A, beta, t0 = D('-.35'), D('.75'), u(x0)
        L = lambda t: mp.log(mp.power(2+D('.7')/t,beta))
        rem = kernel(2*beta*A/3, powers((0,8),(A,-1)), ((A,beta),(0,-beta)), L(t0), t0)
        check('C written real cube root', lambda x: mp.re(u(x)**9*L(u(x))**2/3-rem(u(x),L(u(x)))),
              lambda x: x*x*L(u(x))**2, x0)


def stationary_mobius_cuts():
    for r, reciprocal in ((-D(2), False), (D(1)/3, True)):
        L = mp.log(r)
        N = mp.log(1-1/r if reciprocal else 1-r)
        v = (-1/(r*(r-1)*L) if reciprocal else 1/((1-r)*L))+N/(r*L**2)
        B = lambda x: 1+2*x
        A = lambda x: r*B(x)

        def source(x):
            first = (-1/(A(x)*(A(x)-B(x))*L) if reciprocal else 1/(B(x)*(B(x)-A(x))*L))
            return first+N/(A(x)*B(x)*L**2)

        for x0 in (D('.6'), D('.1')+I/8):
            # The ratios are exactly constant; use their actual values on
            # the cut, not rounded quotients of complex affine factors.
            check('M stationary principal values on cuts', lambda x: -v/(2*B(x)), source,
                  x0, complex_direction=True)


def cube_root_released_charts():
    for e, y0 in ((-D(2), D(1)), (-D(2), D('1.1')+I/9), (D(1)+I, D(1)-I/10)):
        d, p, a, b = D(1), D(2), D('.3'), D('1.1')
        L = lambda y: a+b*mp.log((d+e*y)**2)
        z = lambda y: -e*y/d
        released = lambda y: L(y)*mp.log(z(y))+b*p*mp.polylog(2,1-z(y))
        check('C released complementary letter', released, lambda y: L(y)/y, y0,
              complex_direction=True)
    for e, d in ((D(0), D(2)), (D(2), D(0))):
        p, b, a = D('.7'), D('.9'), D('.3')
        beta0 = b*p if e else 0
        L = lambda y: a+b*mp.log((d+e*y)**p)
        F = lambda y: (L(y)**2+2*beta0*L(y)/9+2*beta0**2/81)/(3*y**9)
        for y0 in (D(1), D('1.1')+I/9):
            check('C stationary or monomial letter', F, lambda y: -3*L(y)**2/y**10, y0,
                  complex_direction=True)


def exponential():
    rows = [(mp.tan, -I, 1, 2*I), (mp.cot, I, -1, 2*I),
            (mp.tanh, 1, 1, 2), (mp.coth, 1, -1, 2)]
    inversions = 0
    for func, eta, sigma, lam in rows:
        for x0 in (D('.18'), D('.44'), D('.71'), D('.32')+I/6, D('.52')-I/8):
            cc = bool(mp.im(x0))
            for a,b in ((D(3),D('.4')),(D('.4'),D('1.1')),(eta,1),(-eta,1),(D(2),0)):
                for slope in ((D('.65'),D(0)) if a == 3 or not b else (D('.65'),)):
                    intercept = D('.34')
                    U = lambda x: a+b*func(intercept+slope*x)
                    u0 = U(x0)
                    if not u0 or (not cc and mp.im(u0) == 0 and u0 <= 0):
                        continue
                    if cc and mp.im(u0) == 0 and mp.re(u0) < 0 and b*slope:
                        continue
                    mu = lam*slope
                    degrees = range(4) if a == 3 and slope else (0, 3)
                    for n in degrees:
                        e, f = D('.63'), D('1.25')
                        P = lambda x: (e+f*x)**n
                        AP = lambda x: (e+f*x)**(n+1)/(f*(n+1))
                        if not b*slope:
                            F = lambda x: AP(x)*mp.log(u0)
                        else:
                            constant, j, factors = mp.log(u0), 0, []
                            z = lambda x: mp.exp(lam*(intercept+slope*x))
                            for sign, A, B in ((1,a+b*eta,sigma*(a-b*eta)),(-1,1,sigma)):
                                if not A:
                                    continue
                                if not B:
                                    j += sign
                                    continue
                                w = lambda x, A=A, B=B: -A*z(x)/B
                                nu = mu
                                if slit(w(x0),1):
                                    w = lambda x, w=w: 1/w(x)
                                    nu = -mu
                                    j += sign
                                    inversions += 1
                                constant -= sign*mp.log(1-w(x0))
                                factors.append((sign,w,nu))

                            def F(x):
                                linear = (x-x0)*AP(x)-(e+f*x)**(n+2)/(f*f*(n+1)*(n+2))
                                return constant*AP(x)+j*mu*linear-mp.fsum(
                                    sign*(-1)**l*mp.factorial(n)/mp.factorial(n-l)*f**l*(e+f*x)**(n-l)
                                    *mp.polylog(l+2,w(x))/nu**(l+1)
                                    for sign,w,nu in factors for l in range(n+1))
                        genuine_real = not cc and mp.im(u0) == 0 and mp.re(u0) > 0
                        if genuine_real:
                            checked = lambda x: mp.re(F(x))
                        else:
                            checked = F
                        check('E exponential Möbius', checked, lambda x: P(x)*mp.log(U(x)), x0,
                              complex_direction=cc)
    assert inversions, 'no reciprocal exponential chart exercised'
    for x0 in (D('.3')+I/6, D('.9')-I/7, D('-1.5')+I/4):
        check('E stationary negative principal log', lambda x: x**3*mp.log(-2)/3,
              lambda x: x*x*mp.log(-2), x0, complex_direction=True)


def worked_reciprocals():
    S = lambda x: mp.sqrt(1-x*x)
    L = lambda x: mp.log(1-x*x)

    def odd(x):
        y = S(x)
        B = -mp.atanh(y)
        H = ((L(x)-2*mp.log(y))*B-mp.polylog(2,1-y)
             -mp.log(y)*mp.log(1+y)-mp.polylog(2,-y))
        return -(y*L(x)/x**2-H+2*B)/2

    for x in (D('.3'), D('-.5'), D('.6')+I/7):
        check('Q1 worked 52478', odd, lambda t: L(t)/(t**3*S(t)), x,
              complex_direction=bool(mp.im(x)))
        check('Q1 worked 52482', lambda t: -S(t)*L(t)/t-2*mp.asin(t),
              lambda t: L(t)/(t**2*S(t)), x, complex_direction=bool(mp.im(x)))


def exponential_coverage_correction():
    # Pairs on the auxiliary cut and a monomial numerator. The source is
    # regular in all three cases. Freeze each choice before differentiation.
    x0, e, f = D('.25'), D('.7'), D('1.3')
    cases = (
        (mp.coth, D(3), D(1), 1, -1, 2, D(4), mp.log(4)/2, False),
        (mp.tanh, D(2), D(1), 1, 1, 2, -D(2), (mp.log(2)+I*mp.pi)/2, True),
        (mp.tan, -I, D(1), -I, 1, 2*I, D(1), D(0), True),
    )
    for func,a,b,eta,sigma,k,z0,c,complex_direction in cases:
        z = lambda x: z0*mp.exp(k*(x-x0))
        L = lambda x: mp.log(a+b*func(c+x-x0))
        mu = k if a-b*eta == 0 else 0
        coeff = (0 if mu else -(a+b*eta)/(sigma*(a-b*eta)), -D(1)/sigma)
        letters = []
        for C in coeff:
            if slit(C*z0, 1):
                letters.append((lambda x, C=C: 1/(C*z(x)), -k, k))
            else:
                letters.append((lambda x, C=C: C*z(x), k, 0))
        for m in range(4):
            def primitive(x):
                A = e+f*x
                V = A**(m+1)/(f*(m+1))
                H = (A**(m+2)/(f*(m+2))-e*V)/f
                W1,K1,nu1 = letters[0]
                W2,K2,nu2 = letters[1]
                slope = mu+nu1-nu2

                def tail(w, rate):
                    return -mp.fsum((-1)**j*mp.factorial(m)/mp.factorial(m-j)*f**j*A**(m-j)
                                    *mp.polylog(j+2,w)/rate**(j+1) for j in range(m+1))

                return (V*(L(x)-mp.log(1-W1(x))+mp.log(1-W2(x))-slope*x)
                        +slope*H+tail(W1(x),K1)-tail(W2(x),K2))

            check('E independent chart corrections', primitive, lambda x: (e+f*x)**m*L(x), x0,
                  complex_direction=complex_direction)


def written_trigonometric_monomials():
    for func, a, c, sigma in ((mp.tan, -I, D(0), -1), (mp.cot, I, mp.pi/4, 1)):
        d, e, f = D(1), D(2), D(1)
        k = -2*I*d
        L = lambda x: mp.log(a+func(c+d*x))
        v = lambda x: sigma*mp.exp(-2*I*c+k*x)
        for m in range(4):
            def F(x):
                A = e+f*x
                V = x if m == 0 else A**(m+1)/(f*(m+1))
                tail = mp.fsum((-1)**j*mp.factorial(m)/mp.factorial(m-j)*f**j*A**(m-j)
                               *mp.polylog(2+j,v(x))/k**(1+j) for j in range(m+1))
                return V*(L(x)+mp.log(1-v(x)))+tail
            for x in (D(0), D('.1')+I/10):
                check('E written trigonometric monomials', F, lambda t: (e+f*t)**m*L(t),
                      x, complex_direction=True)


def written_exponential():
    # These are the actual 3.5.m charts followed by the released continuations,
    # without replacing the original logarithm or projecting the primitive.
    e, f = D('.63'), D('1.25')
    for name, func, a, b, c, d, k, alpha, beta in (
        ('Tan', mp.tan, 2, 1, D(0), 1, 2*I, -(2-I)/(2+I), -1),
        ('Cot', mp.cot, 2, 1, mp.pi/4, 1, 2*I, (2+I)/(2-I), 1),
        ('Tanh', mp.tanh, 2, 1, D(0), 1, 2, -3, -1),
        ('Tanh reflected', mp.tanh, D('.5'), 1, D(0), 1, -2, D(1)/3, -1),
        ('Tanh zero letter', mp.tanh, 1, 1, D(0), 1, -2, 0, -1),
        ('Coth', mp.coth, 3, 1, D(-1), 1, 2, 2, 1),
    ):
        L = lambda x: mp.log(a+b*func(c+d*x))
        z = lambda x: mp.exp(k*(c/d+x))
        for n in range(4):
            P = lambda x: (e+f*x)**n
            V = (lambda x: x) if not n else (lambda x: (e+f*x)**(n+1)/(f*(n+1)))

            def continuation(x, w):
                return -mp.fsum(
                    (-1)**j * mp.factorial(n)/mp.factorial(n-j) * f**j
                    * (e+f*x)**(n-j) * mp.polylog(j+2,w)/k**(j+1)
                    for j in range(n+1))

            def F(x):
                u, v = alpha*z(x), beta*z(x)
                return V(x)*(L(x)-mp.log(1-u)+mp.log(1-v))+continuation(x,u)-continuation(x,v)

            for x in (D('-.1'), D('.2'), D('.1')+I/8):
                check('E written '+name, F, lambda t: P(t)*L(t), x,
                      complex_direction=bool(mp.im(x)))

    for name, a, b, c, k, alpha in (
        ('Coth complements', 3, 1, -1, 2, 2),
        ('Coth complements', 3, 1, 1, 2, 2),
        ('Coth denominator complement', 1, 2, 1, 2, -3),
        ('Coth monomial numerator', 1, 1, 1, -2, None),
    ):
        L = lambda x: mp.log(a+b*mp.coth(c+x))

        def folded(w):
            B = mp.log((1-w)**2)/2
            return B, (mp.polylog(2,1-w)+mp.log(w)*B)/k

        def F(x):
            v = mp.exp(k*(c+x))
            Bv, Dv = folded(v)
            if alpha is None:
                Bu, Du = 0, 0
            elif alpha < 0:
                Bu, Du = mp.log(1-alpha*v), -mp.polylog(2,alpha*v)/k
            else:
                Bu, Du = folded(alpha*v)
            return x*(L(x)-Bu+Bv)+Du-Dv

        for x in (D('-.1'), D('.2'), D('.1')+I/8):
            check('E written '+name, F, L, x, complex_direction=bool(mp.im(x)))


def reciprocal_chart_counterexamples():
    # At the same regular point the sign-selected result jumps, but the
    # other ArcTanh chart gives the holomorphic primitive proved in Lean.
    for label, g, x0 in (('outward', 1, I*D(3)/5), ('inward', -1, I*D(3)/4)):
        Q = lambda x: 1+g*x*x
        L = lambda x: 1+mp.log(Q(x))
        Y = lambda x: mp.sqrt(Q(x))
        assert mp.im(Q(x0)) == 0 and mp.re(Q(x0)) > 0 and x0 != 0

        def chart(x, invert):
            y = Y(x)
            A = mp.atanh(1/y if invert else y)
            return (-(L(x)-2*mp.log(y))*A
                    - (mp.polylog(2, 1-y)+mp.log(y)*mp.log(1+y)+mp.polylog(2, -y)))

        written_inverts = g > 0
        y0 = Y(x0)
        assert slit(1/y0 if written_inverts else y0, 1)
        assert not slit(y0 if written_inverts else 1/y0, 1)
        h = D('1e-19')
        jump = chart(x0+h, written_inverts)-chart(x0-h, written_inverts)
        assert abs(abs(jump)-mp.pi) < D('1e-17'), (label, jump)
        check('Q4 alternate at sign-selected slit', lambda x: chart(x, not written_inverts),
              lambda x: L(x)/(x*Y(x)), x0, complex_direction=True)


def written_simple_poles():
    def fold(z):
        s = mp.sqrt((1-z)**2)
        m = (1+z+s)/2
        u = z/m**2
        return mp.log(1-u)+mp.log(m), -(1-z)/s*mp.polylog(2, u)+mp.log(m)**2/2

    # The origin pole can use the single real letter of the square coordinate.
    for f, g in ((1, 1), (-1, 1), (1, -1), (-1, -1)):
        L = lambda x: 1+mp.log((f+g*x*x)**2)

        def F(x):
            z = -g*x*x/f
            B, G = fold(z)
            return (L(x)-2*B)*mp.log(abs(x))+G

        for x in (D('-.5'), D('.5'), D('-2'), D('2')):
            check('K real origin pole', F, lambda t: L(t)/t, x)

    # For conjugate roots, the bare reciprocal remains real and elementary.
    # Its ArcTan primitive also closes the unweighted log by parts.
    for f, g in ((2, 3), (-2, -3)):
        v = mp.sqrt(D(g)/f)
        Q = lambda x: f+g*x*x
        L = lambda x: 1+mp.log(Q(x)**2)
        V = lambda x: mp.atan(v*x)/(f*v)
        F = lambda x: x*(L(x)-4)+4*f*V(x)
        for x in (D('-2'), D('-.5'), D('0'), D('2')):
            check('K real conjugate bare reciprocal', V, lambda t: 1/Q(t), x)
            check('K real conjugate unweighted log', F, L, x)

    for case, q, h, f, g, letters in (
        ('distinct real roots', -2, 2, -1, 1, ((-1, 1), (1, 1))),
        ('at a root', 1, 2, -1, 1, ((-1, 1), (1, 1))),
        ('double logarithmic root', -2, 2, 0, 1, ((0, 2),)),
    ):
        b, p = D('0.8'), D('1.25')
        L = lambda x: 1+b*mp.log((f+g*x*x)**p)

        def F(x):
            ell = mp.log(mp.sqrt((x-q)**2))
            B, G = 0, 0
            term = 0
            for r, multiplicity in letters:
                if r == q:
                    term -= multiplicity*ell**2/2
                else:
                    br, gr = fold((x-q)/(r-q))
                    B += multiplicity*br
                    G += multiplicity*gr
            return ((L(x)-b*p*B)*ell+b*p*(G+term))/h

        for u in map(D, ('-3.25', '-1.5', '1.5', '3.25')):
            check('K written '+case, F, lambda x: L(x)/(h*(x-q)), u)
            check('K written '+case, F, lambda x: L(x)/(h*(x-q)), u+I/8,
                  complex_direction=True)


def conjugate_pairs():
    b, p = D('0.7'), D('1.25')
    k = b*p
    for f, g, xs in ((4, -3, (D('-.5'), D('.75'))), (-4, 9, (D('-1.25'), D('1.5')))):
        f, g = D(f), D(g)
        S = lambda x: mp.sqrt(f+g*x*x)
        L = lambda x: 1+b*mp.log((f+g*x*x)**p)

        if f > 0:
            v = I*mp.sqrt(-g)

            def term(v, x):
                A = mp.asinh(v/mp.sqrt(f)*x)
                z = -mp.exp(-2*A)
                return (A*(L(x)-2*k*mp.log(1-z))-k*A**2+k*mp.polylog(2,z))/v

            tag = 'Q4 written circular pair'
            weight = S
        else:
            v = I*mp.sqrt(-f)

            def term(v, x):
                y = S(x)/v
                return (-(L(x)-2*k*mp.log(y))*mp.atanh(y)-k*(
                    mp.polylog(2,1-y)+mp.log(y)*mp.log(1+y)+mp.polylog(2,-y)))/v

            tag = 'Q4 written exterior pair'
            weight = lambda x: x*S(x)
        primitive = lambda x: (term(v,x)+term(-v,x))/2
        for x in xs:
            assert abs(mp.im(primitive(x))) < D('1e-59')
            check(tag, primitive, lambda t: L(t)/weight(t), x, complex_direction=True)
            check(tag, primitive, lambda t: L(t)/weight(t), x+I/8, complex_direction=True)

    q, r, h = -D(2), I*mp.sqrt(2), D(2)
    L = lambda x: 1+b*mp.log((2+x*x)**p)

    def F(x):
        z, w = ((x-q)/(s-q) for s in (r,-r))
        ell = mp.log(mp.sqrt((x-q)**2))
        return ((L(x)-k*(mp.log(1-z)+mp.log(1-w)))*ell-k*(mp.polylog(2,z)+mp.polylog(2,w)))/h

    for x in (D('-3.25'), D('1.5')):
        assert abs(mp.im(F(x))) < D('1e-59')
        check('K written conjugate pair', F, lambda t: L(t)/(h*(t-q)), x, complex_direction=True)
        check('K written conjugate pair', F, lambda t: L(t)/(h*(t-q)), x+I/8, complex_direction=True)


if __name__ == '__main__':
    main_quadratic()
    closed_quadratic_bases()
    reciprocal_chart_counterexamples()
    written_simple_poles()
    conjugate_pairs()
    degenerate()
    other()
    stationary_mobius_cuts()
    cube_root_released_charts()
    exponential()
    exponential_coverage_correction()
    written_exponential()
    written_trigonometric_monomials()
    worked_reciprocals()
    for case, count in sorted(counts.items()):
        print(f'{case}: {count}')
    print(f'{sum(counts.values())} derivative comparisons passed (mpmath {mp.__version__}).')
