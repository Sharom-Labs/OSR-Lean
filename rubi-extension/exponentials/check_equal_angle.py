#!/usr/bin/env python3
"""Check the doubled-angle rules without multiplying principal powers."""
import mpmath as m

m.mp.dps = 45


def check(trig, F, f, g, n, sign, pts):
    k = 2 * sign * (m.j if trig else 1)
    S, C = (m.sin, m.cos) if trig else (m.sinh, m.cosh)
    d, e = m.mpf('0.19'), m.mpf('0.72')
    rho = -2 * k * e
    beta = (m.log(F) + n * k * e) / rho
    assert not (m.isint(beta) and beta <= 0)

    def pair(x):
        return m.power(f * S(d + e*x), n) * m.power(g * C(d + e*x), n)

    def quotient(x):
        u = k * (d + e*x)
        z = m.exp(-2*u)
        return pair(x) / (m.exp(n*u) * m.power(1-z, n))

    def primitive(x):
        u = k * (d + e*x)
        z = m.exp(-2*u)
        return quotient(x) * m.power(F, x) * m.exp(n*u) * m.hyp2f1(-n, beta, beta+1, z) / (rho*beta)

    for x in pts:
        assert m.almosteq(m.diff(primitive, x), m.power(F, x) * pair(x), rel_eps=m.mpf('1e-35'))
        assert abs(m.diff(quotient, x)) < m.mpf('1e-35')


if __name__ == '__main__':
    half = m.mpf('0.5')
    pts = [m.mpf(a) for a in ('0.23', '0.41', '0.67')]
    check(False, 2, 2, 3, half, 1, pts)  # 86557
    check(False, 2, -2, 3, -half, -1, [-x-1 for x in pts])  # 86560
    check(False, -2, 2, 3, -half, 1, [x+half*m.j for x in pts])
    check(True, 2, 2, 3, half, 1, [x+half*m.j for x in pts])  # 73220
    check(True, 2, 2, 3, half, -1, [x-half*m.j for x in pts])
    # Unit beta of the reflected chart is not needed: when the preferred
    # beta is zero, the reflected parameter is -n, which is not a pole here.
    check(True, m.exp(-half*2*m.j*m.mpf('0.72')), 2, 3, half, -1, [x-half*m.j for x in pts])
    print('6 doubled-angle cases passed')
