"""Check the partial fractions of 1.2.1.3 and the reciprocal charts of 1.2.2.7-8 at random points.

Run with mpmath: python rubi-extension/quartic-quotients/check_split_poles.py
"""
import random

from mpmath import mp, mpc, mpf, sqrt

mp.dps = 40
random.seed(21)


def number(real):
    r = mpf(random.randint(-24, 24)) / 8
    return r if real else r + 1j * mpf(random.randint(-24, 24)) / 8


def split(k, U, V, Q, m, n, p):
    """Apply the two written rules until no residual matches; yield (coefficient, m, n, p)."""
    (d, e), (f, g), (a, b, c) = U, V, Q
    if m < 0 and n < -1:
        det = e*f - d*g
        yield from split(k*e/det, U, V, Q, m, n+1, p)
        yield from split(-k*g/det, U, V, Q, m+1, n, p)
    elif m < 0 and p < -1:
        det = c*d*d - b*d*e + a*e*e
        yield from split(k*e*e/det, U, V, Q, m, n, p+1)
        yield from split(-k*(b*e-2*c*d)/det, U, V, Q, m+1, n, p)
        yield from split(-k*c/det, U, V, Q, m+2, n, p)
    else:
        yield k, m, n, p


def half(z, r):
    s = sqrt(mpc(z))
    return s ** int(2*r)


def check_split():
    count = 0
    while count < 300:
        real = count % 2 == 0
        a, b, c, d, e, f, g, x = (number(real) for _ in range(8))
        b = 0 if count % 3 == 0 else b
        m = -random.randint(1, 4)
        n, p = (mpf(random.choice((-7, -5, -3, -1, 1))) / 2 for _ in range(2))
        u, v, q = d+e*x, f+g*x, a+b*x+c*x*x
        if min(map(abs, (u, v, q, e*f-d*g, c*d*d-b*d*e+a*e*e))) < mpf(1)/4 or (real and min(v, q) < 0):
            continue
        want = u**m * half(v, n) * half(q, p)
        parts = list(split(mpf(1), (d, e), (f, g), (a, b, c), m, n, p))
        assert all(m >= 0 or (n >= -1 and p >= -1) for _, m, n, p in parts)
        got = sum(k * u**m * half(v, n) * half(q, p) for k, m, n, p in parts)
        assert abs(got-want) < mpf(10)**-20 * (1+abs(want)+sum(abs(k * u**m * half(v, n) * half(q, p)) for k, m, n, p in parts))
        count += 1
    print('partial fractions:', count)


def check_chart():
    """phase(x)*R(u(x))*u'(x) is the integrand, and the phase is locally constant."""
    count = {'real': 0, 'complex': 0}
    while sum(count.values()) < 300:
        real = sum(count.values()) % 2 == 0
        a, b, c, d, e, x, A, B, C, D = (number(real) for _ in range(10))
        b = 0 if random.random() < .3 else b
        j, k, m = random.randint(-2, 2), random.randint(-2, 2), random.randint(-2, 2)
        if min(map(abs, (e, x))) < mpf(1)/8:
            continue
        lin, quad = (lambda y: d+e*y*y), (lambda y: a+b*y*y+c*y**4)
        if min(abs(lin(x)), abs(quad(x))) < mpf(1)/8 or (real and min(lin(x), quad(x)) < 0):
            continue

        def radicands(u):
            return e-d*e*u, c+(b*e-2*c*d)*u+(a*e*e-b*d*e+c*d*d)*u*u

        def phase(y):
            u = 1/lin(y)
            v, w = radicands(u)
            return sqrt(mpc(v))*sqrt(mpc(w))/(e*e*u*u*y*sqrt(mpc(lin(y)))*sqrt(mpc(quad(y))))

        v, w = radicands(1/lin(x))
        if real:
            assert v > 0 and w > 0
        elif min(abs(z.imag) if z.real < 0 else abs(z) for z in map(mpc, (v, w, lin(x), quad(x)))) < mpf(1)/50:
            continue
        u = 1/lin(x)
        t = (1-d*u)/(e*u)
        weight = t**m*(A+B*t+C*t**2+D*t**3)*(d+e*t)**j*(a+b*t+c*t*t)**k
        residual = -(e*weight)/(2*sqrt(mpc(v))*sqrt(mpc(w)))
        got = phase(x)*residual*(-2*e*x/lin(x)**2)
        y = x*x
        want = y**m*(A+B*y+C*y**2+D*y**3)*half(lin(x), j-mpf(1)/2)*half(quad(x), k-mpf(1)/2)
        assert abs(got-want) < mpf(10)**-20*(1+abs(want))
        near = phase(x+mpf(10)**-12)
        assert abs(near-phase(x)) < mpf(10)**-20 and abs(phase(x)**2-1) < mpf(10)**-20
        count['real' if real else 'complex'] += 1
    print('reciprocal charts:', count)


if __name__ == '__main__':
    check_split()
    check_chart()
