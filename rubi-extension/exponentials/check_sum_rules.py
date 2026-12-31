#!/usr/bin/env python3
"""Differentiate the written exponential sum rules on their actual branches."""
import mpmath as m

m.mp.dps = 45


def check(trig, F, a, b, c, d, e, f, g, n, sign, points):
    k = m.j if trig else 1
    cos, sin = (m.cos, m.sin) if trig else (m.cosh, m.sinh)
    h = -m.j * f if trig else f
    A, B = (g + sign * h) / 2, (g - sign * h) / 2
    rho = -2 * sign * k * e
    beta = (b * c * m.log(F) + n * sign * k * e) / rho
    assert A and rho and not (m.isint(beta) and beta <= 0)

    def parts(x):
        u = sign * k * (d + e * x)
        q = -(B / A) * m.exp(-2 * u)
        L = g * cos(d + e * x) + f * sin(d + e * x)
        W = m.power(F, c * (a + b * x))
        return u, q, L, W

    def primitive(x):
        u, q, L, W = parts(x)
        V = m.exp(n * u)
        return m.power(L, n) / (V * m.power(1 - q, n)) * (
            W * V * m.hyp2f1(-n, beta, beta + 1, q) / (rho * beta)
        )

    def ratio(x):
        u, q, L, _ = parts(x)
        return m.power(L, n) / (m.exp(n * u) * m.power(1 - q, n))

    for x in points:
        _, q, L, W = parts(x)
        assert 1 - q and L
        if not (m.isint(n) and n >= 0):
            assert m.im(q) or m.re(q) < 1
        assert m.almosteq(m.diff(primitive, x), W * m.power(L, n), rel_eps=m.mpf('1e-35'))
        assert abs(m.diff(ratio, x)) < m.mpf('1e-35')


def check_special_rate(trig, F, f, g, n, sign, points):
    k = m.j if trig else 1
    cos, sin = (m.cos, m.sin) if trig else (m.cosh, m.sinh)
    h = -m.j * f if trig else f
    A, B = (g + sign * h) / 2, (g - sign * h) / 2
    e = -m.log(F) / ((n + 2) * sign * k)
    rho = -2 * sign * k * e
    d = m.mpf('0.2')

    def source(x):
        L = g * cos(d + e * x) + f * sin(d + e * x)
        return m.power(F, x) * m.power(L, n)

    def primitive(x):
        q = -(B / A) * m.exp(-2 * sign * k * (d + e * x))
        return -(source(x) / (q * m.power(1-q, n))) * m.power(1-q, n+1) / (rho * (n+1))

    for x in points:
        assert m.almosteq(m.diff(primitive, x), source(x), rel_eps=m.mpf('1e-35'))


def check_one_mode(trig, F, f, g, n, sign, points):
    k = m.j if trig else 1
    cos, sin = (m.cos, m.sin) if trig else (m.cosh, m.sinh)
    # Choose the logarithmic weight slope independently of the angle slope.
    e = m.mpf('0.63')
    r = m.log(F) + n*sign*k*e
    zero = abs(r) < 10*m.eps

    assert g == sign*(-m.j*f if trig else f)

    def density(x):
        u = m.mpf('0.2') + e*x
        return m.power(F, x)*m.power(g*cos(u) + f*sin(u), n)

    def primitive(x):
        return x*density(x) if zero else density(x)/r

    for x in points:
        assert m.almosteq(m.diff(primitive, x), density(x), rel_eps=m.mpf('1e-35'))


def main():
    half = m.mpf('0.5')
    real_pts = [m.mpf(x) for x in ('-0.4', '0.2', '0.7')]
    complex_pts = [x + m.j * half for x in real_pts]
    check(False, 2, 0, 1, 1, 0, 1, half, 2, half, 1, real_pts)  # 86618
    check(False, 2, 0, 1, 1, 0, 1, -3, 1, -half, -1, [real_pts[0] - half, *real_pts[:2]])
    check(False, -2, half, 1, half, 0, 1, half, 2, -half, 1, complex_pts)
    check(True, m.e, 0, 2 * m.j, 1, half, 1, 1, 2, -1, 1, complex_pts)  # 73264
    check(True, 2, half, 1, 1, half, 1, 1, 2, half, -1, complex_pts)
    # Terminating Gauss series: no Gauss argument cut even though q > 1.
    check(False, m.e, 0, half, 1, 0, 1, -3, 1, 2, 1, real_pts[:2])
    check_special_rate(False, 2, half, 2, half, -1, real_pts)  # 86623
    check_special_rate(False, -2, half, 2, -half, 1, complex_pts)
    check_special_rate(True, 2, half, 2, -half, -1, complex_pts)  # 73286
    # The single-power rules are the written sum formula with one angle coefficient zero.
    check(False, 2, 0, 1, 1, 1, 1, 2, 0, half, 1, real_pts)
    check(False, 2, 0, 1, 1, -1, 1, -2, 0, half, -1, real_pts)
    check(False, 2, 0, 1, 1, 0, 1, 0, 2, -half, 1, real_pts)
    check(False, 2, 0, 1, 1, 0, 1, 0, 2, -half, -1, real_pts)
    for sign in (1, -1):
        check(True, 2, 0, 1, 1, half, 1, 2, 0, half, sign, complex_pts)
        check(True, 2, 0, 1, 1, half, 1, 0, 2, half, sign, complex_pts)
        check_one_mode(False, 2, sign, 1, half, sign, real_pts)
        check_one_mode(False, m.exp(-half*sign*m.mpf('0.63')), sign, 1, half, sign, real_pts)
        check_one_mode(True, 2, sign*m.j, 1, half, sign, complex_pts)
        check_one_mode(True, m.exp(-half*sign*m.j*m.mpf('0.63')), sign*m.j, 1, half, sign, complex_pts)
    # Matched exponential weight and hyperbolic angle (86621).
    check(False, m.e, 1, 1, 1, 1, 1, half, 2, half, 1, real_pts)
    check(False, m.e, -1, 1, 1, -1, 1, -3, 1, -half, -1, real_pts)
    check_special_rate(False, 2, half, 2, half, 1, real_pts)
    check_special_rate(True, 2, half, 2, -half, 1, complex_pts)
    print('29 sum and single-power cases passed, with derivatives checked at multiple points')


if __name__ == '__main__':
    main()
