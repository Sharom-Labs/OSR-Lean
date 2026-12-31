#!/usr/bin/env python3
"""Check the original-variable recurrence and the worked rational terminal."""
import mpmath as mp
import sympy as sp

mp.mp.dps = 50


def check(primitive, integrand, points):
    for x in points:
        got = mp.diff(primitive, x, direction=1+1j if isinstance(x, mp.mpc) else 1)
        want = integrand(x)
        assert abs(got - want) < mp.mpf('1e-40') * (1 + abs(want)), (x, got, want)


def recurrence(a, b, c, d, e, f, m, p, q, r):
    delta, gamma = b*c-a*d, b*e-a*f
    k = -2*a*(p+1)*delta*gamma

    def terms(x):
        u, v, w = a+b*x*x, c+d*x*x, e+f*x*x
        M, N = delta+d*u, gamma+f*u
        poly = ((m+1)+2*(p+1))*M*N-2*a*(p+1)*(d*gamma+f*delta+d*f*u)
        poly += 2*(u-a)*(d*(q+1)*N+f*(r+1)*M)
        source = x**m * u**p * v**q * w**r
        boundary = (b*b/k)*x**(m+1)*u**(p+1)*v**(q+1)*w**(r+1)
        return source, boundary, poly*u*source/k

    return terms


real = list(map(mp.mpf, ('0.2', '0.5', '1', '2')))
complex_ = [mp.mpc('0.2', '0.3'), mp.mpc('0.7', '-0.2'), mp.mpc('1.1', '0.4')]
for terms, points in (
    (recurrence(1, 1, 2, 1, 3, 1, 0, -2, mp.mpf('.5'), 3), real + complex_),
    (recurrence(1, mp.mpc(1, '.1'), 2, mp.mpc('.9', '.2'), 3, 1,
                mp.mpc('.4', '.2'), mp.mpf('-2.3'), mp.mpc('.7', '.2'), mp.mpf('-.3')), complex_),
):
    for x in points:
        check(lambda y: terms(y)[1]-mp.quad(lambda z: terms(z)[2], [x, y]),
              lambda y: terms(y)[0], [x])

# Construct the exact finite sum using the documented coefficient formula.
s = sp.Symbol('s')
D, T = 1-s*s, 1+s*s
P, Q = D**2-sp.Rational(9, 4)*s*s, 2*D**2+12*s*s
f = sp.Rational(-9, 16)
delta, gamma = f-1, 2*f-3
K = 2*delta*gamma
U = sp.Symbol('U')
M, N = delta+U, gamma+3*U
B = -M*N+2*(gamma+3*delta+3*U)+2*(U-1)*(sp.Rational(3, 2)*N+12*M)
J = sp.cancel(2*T*T*Q**3*B.subs(U, P/D**2)/(D**7*P))
poly = sp.div(*J.as_numer_denom(), s)[0]
poles = []
for z, order in ((-2, 1), (2, 1), (-sp.S.Half, 1), (sp.S.Half, 1), (-1, 11), (1, 11)):
    smooth = sp.cancel((s-z)**order * J)
    num, den = (sp.Poly(h, s, domain=sp.QQ).shift(z) for h in smooth.as_numer_denom())
    coeff = []
    for i in range(order):
        coeff.append((num.nth(i) - sum(den.nth(j)*coeff[i-j] for j in range(1, i+1)))/den.nth(0))
    poles.extend((z, order-i, c) for i, c in enumerate(coeff))
assert sp.cancel(J-poly-sum(c/(s-z)**j for z, j, c in poles)) == 0


def mpq(q):
    return mp.mpf(int(q.p))/int(q.q)


coeffs = [(mpq(sp.Rational(z)), j, mpq(c)) for z, j, c in poles if c]
poly_primitive = sp.lambdify(s, sp.integrate(poly, s), 'mpmath')
terms = recurrence(1, mpq(f), 1, 1, 2, 3, 0, -2, mp.mpf('.5'), 3)


def worked(x):
    y = x/(mp.sqrt(1+x*x)+1)
    log = mp.log if isinstance(x, mp.mpc) else lambda t: mp.log(abs(t))
    integral = poly_primitive(y) + sum(c*log(y-z) if j == 1 else c*(y-z)**(1-j)/(1-j)
                                       for z, j, c in coeffs)
    return terms(x)[1]-integral/mpq(K)


check(worked, lambda x: terms(x)[0], real + complex_)


def monomial_terms(x):
    u, v, w = 1+x*x, 2+2*x*x, 3+x*x
    a, b, c, d, e, f = 1, 1, 2, 2, 3, 1
    m, p, q, r = -4, mp.mpf('-.5'), mp.mpf('-1.5'), mp.mpf('.5')
    k = (m+1)*a*c*e
    R = (m+1)*(b*v*w+a*d*w+a*c*f) + 2*(b*(p+1)*v*w+d*(q+1)*u*w+f*(r+1)*u*v)
    F = x**m*u**p*v**q*w**r
    return F, x*u*v*w*F/k, R*x*x*F/k


for x in real + complex_:
    check(lambda y: monomial_terms(y)[1]-mp.quad(lambda z: monomial_terms(z)[2], [x, y]),
          lambda y: monomial_terms(y)[0], [x])
# Positive-intercept conic with a negative slope at its half-order factor.
def conic_integrand(x):
    return x**2 * (3-x*x/4)**mp.mpf('-1.5') / (1+x*x) * (2+x*x)**2


def chart(x):
    return x/(mp.sqrt(3-x*x/4)+mp.sqrt(3))


def conic_rational(y):
    den = 1+y*y/4
    x = 2*mp.sqrt(3)*y/den
    return 2/den*x**2/(3-x*x/4)/(1+x*x)*(2+x*x)**2


for x in real + complex_:
    check(lambda y: mp.quad(conic_rational, [chart(x), chart(y)]), conic_integrand, [x])
print('31 derivative checks and one exact partial-fraction identity passed')

# Signed first-kind terminal (including negative x and the regular origin).
def first_kind(x):
    w = mp.sqrt(3)*x/mp.sqrt(1+2*x*x)
    return mp.ellipf(mp.asin(w), mp.mpf(1)/3)/mp.sqrt(3)


check(first_kind, lambda x: 1/(mp.sqrt(1-x*x)*mp.sqrt(1+x*x)*mp.sqrt(1+2*x*x)),
      [mp.mpf('-0.5'), mp.mpf(0), mp.mpf('0.5'), mp.mpc('0.3', '0.2')])


def second_kind(x):
    w = mp.sqrt(3)*x/mp.sqrt(1+2*x*x)
    return mp.ellipe(mp.asin(w), mp.mpf(1)/3)/mp.sqrt(3)


def infinity_pole(x):
    w = mp.sqrt(3)*x/mp.sqrt(1+2*x*x)
    phi, k = mp.asin(w), mp.mpf(1)/3
    return (mp.ellippi(2*k, phi, k)-mp.ellipf(phi, k))/(2*mp.sqrt(3))


for primitive, weight in ((second_kind, lambda x: (1+x*x)/(1+2*x*x)), (infinity_pole, lambda x: x*x)):
    check(primitive, lambda x: weight(x)/(mp.sqrt(1-x*x)*mp.sqrt(1+x*x)*mp.sqrt(1+2*x*x)),
          [mp.mpf('-0.5'), mp.mpf(0), mp.mpf('0.5'), mp.mpc('0.3', '0.2')])
