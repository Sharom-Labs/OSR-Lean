#!/usr/bin/env python3
"""Check the Appell result and its written quotient in both orientations."""
import mpmath as m

m.mp.dps = 45


def check(trig, F, f, g, p, q, sign, points, slope=None):
    S, C = (m.sin, m.cos) if trig else (m.sinh, m.cosh)
    k = sign * (m.j if trig else 1)
    d, e = m.mpf('0.19'), m.mpf('0.72')
    rho = -2*k*e
    rate = m.log(F) if slope is None else slope
    beta = (rate + (p+q)*k*e)/rho
    assert p*q*(p-q)
    assert not (m.isint(beta) and beta <= 0)

    def pair(x):
        angle = d + e*x
        return m.power(f*S(angle), p) * m.power(g*C(angle), q)

    def coordinate(x):
        u = k*(d + e*x)
        return m.exp(-2*u), m.exp((p+q)*u)

    def quotient(x):
        z, X = coordinate(x)
        return pair(x)/(X*m.power(1-z, p)*m.power(1+z, q))

    def primitive(x):
        z, X = coordinate(x)
        return quotient(x)*m.exp(rate*x)*X*m.appellf1(beta, -p, -q, beta+1, z, -z)/(rho*beta)

    for x in points:
        assert abs(m.diff(quotient, x)) < m.mpf('1e-35')
        assert m.almosteq(m.diff(primitive, x), m.exp(rate*x)*pair(x), rel_eps=m.mpf('1e-35'))


if __name__ == '__main__':
    p, q = -m.mpf('0.5'), m.mpf('0.75')
    pts = [m.mpf(a) for a in ('0.23', '0.41', '0.67')]
    check(False, 2, 2, 3, p, q, 1, pts)
    check(False, 2, -2, 3, p, q, -1, [-x-1 for x in pts])
    check(False, -2, 2, 3, p, q, 1, [x+0.25*m.j for x in pts])
    check(True, 2, 2, 3, p, q, 1, [x-0.8*m.j for x in pts])
    check(True, 2, 2, 3, p, q, -1, [x+0.8*m.j for x in pts])
    # Positive hyperbolic chart has beta = 0, but the reflected one has beta = -(p+q).
    check(False, 2, -2, 3, p, q, -1, [-x-1 for x in pts], slope=-(p+q)*m.mpf('0.72'))
    # The written reciprocal heads have a fixed order of -1.
    for order in [(-1, q), (p, -1)]:
        for sign in (1, -1):
            check(False, 2, 2, 3, *order, sign, pts if sign == 1 else [-x-1 for x in pts])
            check(True, 2, 2, 3, *order, sign, [x-sign*0.8*m.j for x in pts])
    e = m.mpf('0.72')
    for order in [(p, q), (-1, q), (p, -1)]:
        # This selects, rather than merely testing, the negative circular chart.
        check(True, 2, 2, 3, *order, -1, [x+0.8*m.j for x in pts], slope=-sum(order)*m.j*e)
    check(False, 2, 2, 3, -1, q, -1, [-x-1 for x in pts], slope=(1-q)*e)
    print('18 Appell cases passed')
