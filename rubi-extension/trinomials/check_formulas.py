#!/usr/bin/env python3
"""Differentiate the planned formulas with mpmath (no reference primitives)."""
import sys

import mpmath as mp

mp.mp.dps = 55
M = mp.mpf
C = mp.mpc
EPS = M('1e-30')
checks = 0


def check(name, primitive, integrand, points):
    global checks
    for x in points:
        step = M('1e-12')
        got = (8*(primitive(x+step)-primitive(x-step))
               - (primitive(x+2*step)-primitive(x-2*step)))/(12*step)
        want = integrand(x)
        assert abs(got - want) <= EPS * max(1, abs(want)), (name, x, got, want)
        checks += 1


def grid(x):
    return [x - M('.037'), x, x + M('.031')]


def rational_checks():
    for x0 in [M('.32'), C('.32', '.21'), M('-.32')]:
        for d, e in [(M(2), M(3)), (M(0), M(3)), (M(2), M(0))]:
            y = lambda x: mp.sqrt(d + e*x*x)
            if not d or not e:
                k = y(x0)/x0 if not d else y(x0)
                check('E linear/constant conic', lambda x: x/k if d else mp.log(x/x0)/k,
                      lambda x: 1/y(x), grid(x0))
                continue
            y0 = y(x0)
            Z = lambda x: e*(x+x0)/(y(x)+y0)
            X = lambda z: x0+(2*e*x0-2*y0*z)/(z*z-e)
            Y = lambda z: y0+z*(X(z)-x0)
            center = Z(x0)
            # X'/Y = -2/(z²-e); use the actual R linear-pole primitives.
            k = mp.sqrt(e)
            P = lambda z: (mp.log((z+k)/(center+k))-mp.log((z-k)/(center-k)))/k
            check('E conic with an origin', lambda x: P(Z(x)), lambda x: 1/y(x), grid(x0))
            # Stronger: compare the full rational residual by integrating it locally.
            Xp = lambda z: (-2*y0*(z*z-e)-2*z*(2*e*x0-2*y0*z))/(z*z-e)**2
            def residual(z):
                x = X(z)
                return x**4*(d+e*x*x)**(-1)*Xp(z)/(Y(z)*(2+x*x+3*x**4)**2)
            check('E weighted conic', lambda x: mp.quad(residual, [center,Z(x)]),
                  lambda x: x**4/(y(x)**3*(2+x*x+3*x**4)**2), grid(x0))
        for a,b,c in [(M(0),M(2),M(1)), (M(3),M(2),M(1))]:
            p = lambda x: a*x*x+b*x+c
            y = lambda x: mp.sqrt(p(x))
            y0 = y(x0)
            z = lambda x: (a*(x+x0)+b)/(y(x)+y0)
            X = lambda s: x0+(2*a*x0+b-2*y0*s)/(s*s-a)
            check('general conic inverse', lambda x: X(z(x)), lambda x: 1, grid(x0))
        for n in [1,2,4]:
            h,k = M('.17'),M('.83')
            Q = lambda x: (x-h)**2+k*k
            def I(j,x):
                if j==1:
                    return mp.atan((x-h)/k)/k
                return (x-h)/(2*k*k*(j-1)*Q(x)**(j-1))+(2*j-3)*I(j-1,x)/(2*k*k*(j-1))
            check('R quadratic pole', lambda x: I(n,x), lambda x: Q(x)**(-n), grid(x0))
            check('R Q-prime numerator', lambda x: mp.log(Q(x)) if n==1 else Q(x)**(1-n)/(1-n),
                  lambda x: 2*(x-h)/Q(x)**n, grid(x0))
            r = M('1.9')
            check('R linear pole', lambda x: mp.log((x-r)/(x0-r)) if n==1 else (x-r)**(1-n)/(1-n),
                  lambda x: (x-r)**(-n), grid(x0))
        def res(t):
            return (2/t**2+3/t)/(2*(2+t+3*t*t)**2)
        check('R odd substitution', lambda x: mp.quad(res,[x0*x0,x*x]),
              lambda x: (2+3*x*x)/(x**3*(2+x*x+3*x**4)**2),grid(x0))


def factor_checks():
    for a,b,c,x0 in [(M(1),M(0),M(-2),M('.4')), (M(-1),M(0),M(2),M('1.2')),
                     (M(4),M(-4),M(1),M('.7')), (M(0),M(1),M(1),M('.6')),
                     (M(2),M(1),M(3),C('.4','.27')), (C('1','1'),M(0),M(2),C('.2','.3'))]:
        T = lambda x: a+b*x*x+c*x**4
        dd = mp.sqrt(b*b-4*a*c)
        roots = [(-b+dd)/(2*c),(-b-dd)/(2*c)]
        phases = [abs(x0*x0-r)/(x0*x0-r) for r in roots]
        for p in [M(-2), M('1.5'), M('-.5')]:
            pair = lambda x: mp.fprod((v*(x*x-r))**p for v,r in zip(phases,roots))
            mul = T(x0)**p/pair(x0)
            def primitive(x):
                return mul*mp.quad(lambda v: v**2*(2+v*v)**M('-.5')*pair(v),[x0,x])
            check('J signed/phased factors',primitive,
                  lambda x: x*x*(2+x*x)**M('-.5')*T(x)**p,grid(x0))


def worked_factor_checks():
    # 38135: one set of coefficients, two real intervals and a principal chart.
    a, c, d, e = map(M, (1, -2, 1, 1))
    P = lambda y: a*(1-e*y*y)**2+c*d*d*y**4
    N = lambda y: (1-e*y*y)**3
    y = lambda x: x/mp.sqrt(d+e*x*x)
    roots = []
    for sign in (-1, 1):
        root = mp.sqrt((a*e+sign*d*mp.sqrt(-a*c))/(a*e*e+c*d*d))
        roots.extend((root, -root))
    parts = []
    for r in roots:
        L = mp.diff(P, r)
        parts.append((r, N(r)/L**2, mp.diff(N, r)/L**2-N(r)*mp.diff(P, r, 2)/L**3))

    def real_primitive(x):
        total = M(0)
        for r, A, B in parts:
            h, k = mp.re(r), mp.im(r)
            z = y(x)-h
            if k == 0:
                total += -A/z+B*mp.log(abs(z))
            elif k > 0:
                total += (-2*(mp.re(A)*z-mp.im(A)*k)/(z*z+k*k)
                          +mp.re(B)*mp.log(z*z+k*k)-2*mp.im(B)*mp.atan(z/k))
        return total

    center = C('.5', '.5')

    def complex_primitive(x):
        return mp.fsum(-A/(y(x)-r)+B*mp.log((y(x)-r)/(y(center)-r))
                       for r, A, B in parts)

    source = lambda x: 1/(mp.sqrt(d+e*x*x)*(a+c*x**4)**2)
    check('38135 real first interval', real_primitive, source, grid(M('.5')))
    check('38135 real second interval', real_primitive, source, grid(M('1.2')))
    check('38135 principal complex chart', complex_primitive, source, grid(center))


def kernels(phi,k,s,side=1):
    """Real chart, or its local complex continuation with fixed log signs."""
    F,E = mp.ellipf(phi,k),mp.ellipe(phi,k)
    z,S = mp.cos(phi),mp.sin(phi)
    K = mp.sqrt(1-k*S*S)
    U = S/K
    V = 2*S*K/(1+z)+F-2*E
    def L(lam):
        if lam==0:
            return U
        if lam>0:
            return mp.atan(mp.sqrt(lam)*U)/mp.sqrt(lam)
        q = mp.sqrt(-lam)
        rat = (1+q*U)/(1-q*U)
        return mp.log(mp.sign(mp.re(rat))*rat)/(2*q)
    if s is None:
        return F,V,0
    if s==-1:
        J=(F+L(k))/2
    elif s==1:
        J=-(F+L(k-1))/2
    else:
        b,d,a = 1+s,-4*s,1-s
        n = -b*b/d
        if s<0:
            bracket = a*mp.ellippi(n,phi,k)+b*L(k-n)
        else:
            Lp = side*mp.sqrt(n-k)*U
            ratio = (1-k/n*S*S)*(1+Lp)**2/(z-(a/b)*Lp)**2
            bracket = a*(F-mp.ellippi(k/n,phi,k))+b*side*mp.log(ratio)/(2*mp.sqrt(n-k))
        J = -F/b+2*bracket/(b*d)
    return F,V,J


def elliptic_checks():
    for s in [None, M(-1), M(1), M(-2), M(3), M('0.26')]:
        k=M('.31')
        for x0 in [M('.43'), M('-.43'), M('1.37'), C('1.19','.11'), C('-.62','.14')]:
            side=mp.sign(mp.re(x0))
            points=grid(x0)
            if s==3:
                # v=1/s is not an actual pole. Test the reflected point itself.
                reflected = side*2*mp.atan(1/mp.sqrt(s))
                assert mp.isfinite(kernels(reflected,k,s,side)[2])
                points += [reflected]
            K = lambda x: mp.sqrt(1-k*mp.sin(x)**2)
            check('H2 F', lambda x:kernels(x,k,None)[0], lambda x:1/K(x), points)
            check('H2 V', lambda x:kernels(x,k,None)[1], lambda x:mp.tan(x/2)**2/K(x), points)
            if s is not None:
                check('H2 pole',lambda x:kernels(x,k,s,side)[2],
                      lambda x:1/((mp.tan(x/2)**2-s)*K(x)),points)
    # End-to-end double-radical examples. Solve for the coefficients of a
    # certificate in the H1 normal form, independently of the derivative check.
    for d,e,a,b,c,j,Q,B in [(2,3,2,1,3,-1,-1,-1), (2,3,2,1,3,0,1,1),
                            (2,-3,2,1,3,1,0,0), (2,0,2,1,3,1,0,0)]:
        d,e,a,b,c=map(M,(d,e,a,b,c))
        D=lambda t:d+e*t
        T=lambda t:a+b*t+c*t*t
        if e:
            tau=-d/e
            t=lambda u:tau+1/u
            u=lambda x:1/(x*x-tau)
            W=lambda x:u(x)**2*x*mp.sqrt(D(x*x))*mp.sqrt(T(x*x))
            P=lambda u:e*(tau*u+1)*(a*u*u+b*(tau*u+1)*u+c*(tau*u+1)**2)
            r=-1/tau
            pair=1/((-b+mp.sqrt(b*b-4*a*c))/(2*c)-tau)
            lc=-d*T(tau)
            R=lambda u:-t(u)**j*D(t(u))**Q*T(t(u))**B/2
        else:
            t=lambda u:u
            u=lambda x:x*x
            W=lambda x:x*mp.sqrt(D(x*x))*mp.sqrt(T(x*x))
            P=lambda u:u*d*T(u)
            r=M(0)
            pair=(-b+mp.sqrt(b*b-4*a*c))/(2*c)
            lc=d*c
            R=lambda u:t(u)**j*D(t(u))**Q*T(t(u))**B/2
        g=lambda u:(u-mp.re(pair))**2+mp.im(pair)**2
        A=[]
        if j<0:
            A += [lambda u:1/(u-r)]
        if B<0:
            A += [lambda u:1/g(u),lambda u:u/g(u)]
        if e and j+Q+2*B>1:
            A += [lambda u,k=k: u**(-k) for k in range(1,j+Q+2*B)]
        res=[lambda u:M(1),lambda u:u]
        pole=bool(e and j+Q+2*B>0)
        if pole:
            res += [lambda u:1/u]
        def Df(A,u):
            return P(u)*mp.diff(A,u)+mp.diff(P,u)*A(u)/2
        fs=[lambda u,A=A:Df(A,u) for A in A]+res
        us=[M('3.1')+k*M('.41') for k in range(len(fs))]
        coeff=mp.lu_solve(mp.matrix([[q(v) for q in fs] for v in us]),mp.matrix([R(v) for v in us]))
        sig=mp.sign(lc)
        h=abs(r-pair)
        k=(1-sig*(r-mp.re(pair))/h)/2
        s=-r/(sig*h) if pole else None
        common=sig*h/mp.sqrt(abs(lc)*h**3)
        for x0 in [M('.28'),M('-.34'),C('.28','.09')]+([M(0)] if j>=0 else []):
            def primitive(x):
                v=u(x)
                quotient=sig/(h*tau*(x*x-tau)) if e else sig/h
                phi=2*mp.atan(x*mp.sqrt(quotient))
                side=mp.sign(mp.re(phi)) or 1
                F,V,J=kernels(phi,k,s,side)
                cut=len(A)
                return (W(x)*sum(coeff[i]*fn(v) for i,fn in enumerate(A))+
                        common*((coeff[cut]+r*coeff[cut+1])*F+sig*h*coeff[cut+1]*V+
                                (coeff[cut+2]*J/(sig*h) if pole else 0)))
            check('H full cubic',primitive,lambda x:x**(2*j)*D(x*x)**(Q-M('.5'))*T(x*x)**(B-M('.5')),grid(x0))
    # Explicit pole-cancellation certificates: branch quadratic, a repeated
    # nonbranch pole, and polynomial leading degree in one cubic.
    P=lambda u:(u-2)*(u*u+1)
    A=lambda u:(2+u)/(u*u+1)**2+3/u**3+2*u**4
    # For the branch term use (g=u²+1, g'=2u), P'/2=(g+(u−2)g')/2.
    branch=lambda u: (u-2)/(u*u+1)-M('1.5')*(u-2)*(2+u)*2*u/(u*u+1)**2+(2+u)/(2*(u*u+1))
    nonbranch=lambda u:-9*P(u)/u**4+3*(3*u*u-4*u+1)/(2*u**3)
    polynomial=lambda u:8*P(u)*u**3+(3*u*u-4*u+1)*u**4
    for x0 in [M('2.4'),C('2.4','.21')]:
        check('H1 correction',lambda u:mp.sqrt(P(u))*A(u),
              lambda u:(branch(u)+nonbranch(u)+polynomial(u))/mp.sqrt(P(u)), grid(x0))


def unweighted_simple_pole_check():
    """Work problem 37893: a = d = 1, c = -1, and both signs of e."""
    length = mp.sqrt(M(1)/2)
    gain = mp.sqrt(2*length**3)
    for e in map(M, [-1, 1]):
        r, alpha = e, e/2
        k = (1 + (r-alpha)/length)/2
        s = r/length

        def primitive(x):
            w = x/mp.sqrt(length*(1 + e*x*x))
            phi = 2*mp.atan(w)
            _, _, J = kernels(phi, k, s, mp.sign(x) or 1)
            return -e*J/(2*gain)

        for x0 in map(M, ['-.6', '0', '.6']):
            check('37893 signed simple pole', primitive,
                  lambda x:mp.sqrt(1 + e*x*x)/mp.sqrt(1 + x**4), grid(x0))


def unweighted_zero_intercept_check():
    """Work problem 37893 at zero intercept, on real and principal sheets."""
    def radical(x):
        return mp.sqrt(1 + x**4)

    for x0 in [M('-.7'), M('.6')]:
        sign = mp.sign(x0)
        check('37893 zero intercept real', lambda x:sign*mp.log(x*x + radical(x))/2,
              lambda x:abs(x)/radical(x), grid(x0))

    for e, x0 in [(M(1), C('.6','.2')), (M(-1), C('.6','.2')), (M(-1), C('-.6','.2'))]:
        phase = x0/mp.sqrt(e*x0*x0)
        check('37893 zero intercept complex', lambda x:phase*e*mp.log(x*x + radical(x))/2,
              lambda x:mp.sqrt(e*x*x)/radical(x), grid(x0))


def shared_factor_checks():
    for x0,sign,d,e in [(M('.42'),1,M(1),M(1)), (M('1.33'),-1,M(1),M(1)),
                         (M('-.42'),1,M(-1),M(1)), (C('.4','.19'),1,M(1),M(1)),
                         (C('1.33','.16'),-1,M(1),M(1))]:
        D=lambda t:d+e*t
        L=lambda t:sign*(d-e*t)
        T=lambda t:D(t)*L(t)
        t0=x0*x0
        phase1=abs(D(t0))/D(t0)
        phase2=abs(L(t0))/L(t0)
        for p in [M('1.5'),M('-.5'),M('-4.5')]:
            term=lambda x:(phase1*D(x*x))**(p+1)*(phase2*L(x*x))**p
            mul=D(t0)*T(t0)**p/term(x0)
            src=lambda x:D(x*x)*T(x*x)**p
            check('C0 signed/phased pair',lambda x:mul*mp.quad(term,[x0,x]),src,grid(x0))
            pht=abs(t0)/t0
            W=lambda t: x0/mp.sqrt(pht*t0)*mp.sqrt(pht*t)*mp.sqrt(T(t))
            R=lambda t:D(t)*T(t)**(p+M('.5'))/2
            check('C0 cubic differential',lambda x:mp.quad(lambda t:R(t)/W(t),[t0,x*x]),src,grid(x0))
    for x0 in [M('.42'), M('-.42'), C('.42','.11')]:
        t0=x0*x0
        T=lambda t:2+t+3*t*t
        # G=3t²T, Q=q+1/2=1, B=p+1/2=-1, j=0.
        tphase=abs(t0)/t0
        X=lambda t:x0*mp.sqrt(tphase*t)/mp.sqrt(tphase*t0)
        Y=lambda t:X(t)*mp.sqrt(3*t)*mp.sqrt(T(t))/t
        check('H square extraction',lambda x:mp.quad(lambda t:3/(2*T(t)*Y(t)),[t0,x*x]),
              lambda x:mp.sqrt(3*x*x)*T(x*x)**M('-1.5'),grid(x0))


def exterior_shared_checks():
    """Written C0 reciprocal chart followed by released rule 66."""
    for p in [M('-1.5'), M('-2.5'), M('-3.5'), M('-4.5')]:
        m = int(-4*p-4)
        alpha = M(m+1)/2
        def primitive(x):
            y = 1/x
            return y**(m+1)*mp.appellf1(alpha, -p-1, -p, alpha+1, y*y, -y*y)/(m+1)
        def integrand(x):
            return (1-x*x)*(x**4-1)**p
        for x0 in [M('-1.4'), M('1.4')]:
            check('C0 exterior terminal', primitive, integrand, grid(x0))


    def positive_primitive(x):
        y = 1/x
        return y**(-5)*mp.appellf1(-M(5)/2, -M(3)/2, -M(1)/2, -M(3)/2, -y*y, y*y)/5
    for x0 in [M('-1.4'), M('1.4')]:
        check('C0 positive exterior terminal', positive_primitive,
              lambda x: (1+x*x)*mp.sqrt(x**4-1), grid(x0))


def split_moment_check():
    """Work problem 38978 on the positive-intercept chart."""
    def primitive(x):
        U, V, W = 4 + 2*x*x, 2 + 2*x*x, 1 + 3*x*x
        phi = mp.asin(mp.sqrt(M(5)/2)*x/mp.sqrt(W))
        F = mp.ellipf(phi, M(4)/5)
        E = mp.ellipe(phi, M(4)/5)
        Pi = mp.ellippi(M(6)/5, phi, M(4)/5)
        scale = mp.sqrt(M(5)/2)*mp.sqrt(4)*mp.sqrt(2)
        return 3*x*mp.sqrt(U)*mp.sqrt(V)/(4*mp.sqrt(W)) + (5*F/3-8*Pi/3-5*E)/scale
    def integrand(x):
        return x*x*mp.sqrt(1+3*x*x)/mp.sqrt(2+3*x*x+x**4)
    for x0 in [M('-.7'), M(0), M('.6'), C('.3','.2')]:
        check('J 38978 terminal', primitive, integrand, grid(x0))


def unweighted_conic_check():
    """Work problem 37791 on both sides of the real poles."""
    root = mp.sqrt(2)

    def block(u, sign):
        a = (sign / (4 * root) - 1 / (4 * root**2)) / 4
        b = (-sign / (4 * root) - 1 / (4 * root**2)) / 4
        c = (1 / (8 * root**2) - M(1) / 8) / (2 * root)
        return -a / (u - root) - b / (u + root) + c * mp.log(abs((u-root)/(u+root)))

    def primitive(x):
        z = x / (mp.sqrt(1 + x*x) + 1)
        return 8 * (block(z + 1, 1) + block(z - 1, -1))

    for x0 in map(M, ['-1.4', '-0.5', '0.5', '1.4']):
        check('37791 unweighted finite conic', primitive,
              lambda x: mp.sqrt(1 + x*x)**5 / (1 - x**4)**2, grid(x0))


def appell_checks():
    for x0,m,q,r,s,k in [(M('.43'),M('.7'),M('-.6'),M('1.7'),0,2),
                         (M('-.43'),M(2),M('1.6'),M('-1.7'),0,3),
                         (M(0),M(0),M('-1.6'),M('1.7'),0,3),
                         (C('.43','.17'),C('.2','.3'),C('-.8','.2'),C('1.7','.4'),1,2),
                         (C('.43','.17'),M(0),M('-.6'),M('1.7'),-1,0)]:
        a=(m+2*s+1)/2
        f,d,e=M('1.3'),M(2),M('.7')
        def primitive(x):
            t=x*x
            return d**q*x**(2*s)*(f*x)**m*x*mp.appellf1(a,-q,k,a+1,-e*t/d,t/r if k else 0)/(2*a)
        def src(x):
            t=x*x
            return x**(2*s)*(f*x)**m*(d+e*t)**q*(1-t/r)**(-k)
        check('A centered Appell',primitive,src,grid(x0))


def symbolic_binomial_order_checks():
    # The written quadratic-pole recurrence raises one order at each step.
    # Normalize to the symmetric poles before comparing the coefficients.
    from collections import Counter
    from functools import cache
    from fractions import Fraction

    @cache
    def split(i, j):
        if i == 0 or j == 0:
            return Counter({(i, j): Fraction(1)})
        return Counter({pole: coeff/2 for pole, coeff in
                        (split(i-1, j) + split(i, j-1)).items()})

    assert split(2, 2) == {(1, 0): Fraction(1, 4), (0, 1): Fraction(1, 4),
                           (2, 0): Fraction(1, 4), (0, 2): Fraction(1, 4)}
    assert split(3, 3) == {
        **{pole: Fraction(3, 16) for pole in split(2, 2)},
        (3, 0): Fraction(1, 8), (0, 3): Fraction(1, 8),
    }

    for a, r, e, q, x0 in (
        (M(2), M('.8'), M('.7'), M('1')/3, M('.44')),
        (M(-2), M('.8'), M('.7'), -M('4')/3, M('-.44')),
        (C(2, 1), C('.8', '.3'), C('.7', '.2'), C('.3', '.2'), C('.44', '.1')),
    ):
        d = M('1.3')
        c = -a*r*r
        for n in (2, 3):
            coeffs = split(n, n)

            def primitive(x):
                def term(i, j):
                    pole, k = (r, i) if j == 0 else (-r, j)
                    return x*mp.appellf1(M('.5'), -q, k, M('1.5'), -e*x*x/d, pole*x*x)

                return d**q/a**n * sum(M(v.numerator)/v.denominator * term(*ij)
                                       for ij, v in coeffs.items())

            def source(x):
                return (d+e*x*x)**q/(a+c*x**4)**n

            check(f'symbolic binomial order, pole order {n}', primitive, source, grid(x0)+[M(0)])


if __name__=='__main__':
    if sys.argv[1:] == ['--first-hand-in']:
        worked_factor_checks()
        split_moment_check()
    else:
        rational_checks()
        factor_checks()
        worked_factor_checks()
        split_moment_check()
        elliptic_checks()
        unweighted_simple_pole_check()
        unweighted_zero_intercept_check()
        shared_factor_checks()
        exterior_shared_checks()
        unweighted_conic_check()
        appell_checks()
        symbolic_binomial_order_checks()
    print(f'{checks} derivative checks passed')
