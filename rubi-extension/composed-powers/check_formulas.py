"""Derivative checks on fixed regular charts; no reference antiderivatives."""

from collections import Counter
import json
from math import comb
from pathlib import Path
import sys

import mpmath as mp


mp.mp.dps = 40
D = mp.mpf
J = mp.j
STEP = D('1e-13')
TOL = D('1e-21')
checks = Counter()


def off(z):
    return mp.im(z) != 0 or mp.re(z) < 1


def power(z, p):
    assert z == 0 and mp.isint(p) and p >= 0 or (
        z != 0 and (mp.isint(p) or mp.im(z) != 0 or mp.re(z) > 0)), (z, p)
    return z ** p


class DerivativeMismatch(AssertionError):
    pass


def compare(actual, expected, label):
    if not abs(actual - expected) <= TOL * (1 + abs(expected)):
        raise DerivativeMismatch(label, actual, expected)


def check(label, F, f, x, complex_chart):
    expected = f(x)
    for dz in (STEP, J * STEP) if complex_chart else (STEP,):
        right, left = F(x + dz), F(x - dz)
        if not complex_chart:
            assert mp.im(expected) == mp.im(right) == mp.im(left) == 0, (label, x)
        compare((right-left) / (2 * dz), expected, (label, x))
        checks[label] += 1


def local_primitive(weight, anchor):
    # Simpson quadrature on the short interval in the derivative stencil.
    w0 = weight(anchor)
    return lambda t: (t-anchor) * (w0 + 4*weight((anchor+t)/2) + weight(t))/6


def log_chart(t, use_complex):
    if use_complex:
        return mp.log(t if off(1 - t) else -t)
    return mp.log(abs(t))


def monomial_primitive(t, p, use_complex):
    return log_chart(t, use_complex) if p == -1 else power(t, p + 1) / (p + 1)


def pole(t, p, h, ell, letter=None):
    assert t != 0 and h != 0 and t != h and not mp.isint(p)
    if letter == 'direct' or letter is None and off(t / h):
        assert off(t / h)
        alpha = p + 1
        return (-h) ** (-ell) * power(t, alpha) * mp.hyp2f1(ell, alpha, alpha + 1, t / h) / alpha
    s, alpha = 1 / t, ell - p - 1
    assert off(h * s)
    return -power(s, alpha) * mp.hyp2f1(ell, alpha, alpha + 1, h * s) / alpha


def multiply(left, right):
    product = [D(0)] * (len(left) + len(right) - 1)
    for i, u in enumerate(left):
        for j, v in enumerate(right):
            product[i + j] += u * v
    return product


def shift(poly, h):
    return [sum(poly[j] * comb(j, i) * h ** (j - i) for j in range(i, len(poly)))
            for i in range(len(poly))]


def affine_coeffs(j, k, c, a, b):
    """Polynomial/pole coefficients of u^(j-1)(u^j-c)^(k-1) in t=a+b*u."""
    if c == 0:
        expo, factor, roots = j * k - 1, D(1), []
    elif j > 0:
        expo, factor = j - 1, D(1)
        roots = [c] if j == 1 else [mp.sqrt(c), -mp.sqrt(c)]
    else:
        expo, factor = -abs(j) * k - 1, (-c) ** (k - 1)
        roots = [1 / c] if j == -1 else [1 / mp.sqrt(c), -1 / mp.sqrt(c)]
    powers = [(a, expo)] + [(a + b * root, k - 1) for root in roots]
    factor *= b ** (-sum(m for _, m in powers))
    numerator, denominator, poles = [factor], [D(1)], []
    for center, m in powers:
        if m < 0:
            poles.append((center, -m))
        for _ in range(abs(m)):
            if m > 0:
                numerator = multiply(numerator, [-center, 1])
            else:
                denominator = multiply(denominator, [-center, 1])

    remainder = numerator.copy()
    quotient = [D(0)] * max(0, len(numerator) - len(denominator) + 1)
    for i in reversed(range(len(quotient))):
        quotient[i] = remainder[i + len(denominator) - 1]
        for k1, coefficient in enumerate(denominator):
            remainder[i + k1] -= quotient[i] * coefficient

    # Expand the numerator divided by all *other* pole factors about each pole.
    residue = []
    for center, m in poles:
        truncated = shift(numerator, center)[:m]
        for other, ell in poles:
            if other == center:
                continue
            delta = center - other
            truncated = multiply(truncated, [(-1)**i * comb(ell + i - 1, i) / delta**(ell + i)
                                             for i in range(m)])[:m]
        residue.extend((center, m - i, v) for i, v in enumerate(truncated))
    return quotient, residue


def s1_terminal(j, k, c, a, b, p, use_complex):
    poly, residue = affine_coeffs(j, k, c, a, b)

    def F(u, base_u):
        t = a + b * u
        base_t = a + b * base_u
        coeff = sum(v * t ** i for i, v in enumerate(poly))
        coeff += sum(v / (t - h) ** ell for h, ell, v in residue)
        compare(coeff, u ** (j - 1) * (u ** j - c) ** (k - 1), 'rational split')
        return (sum(v * monomial_primitive(t, p + i, use_complex) for i, v in enumerate(poly) if v)
                + sum(v * (pole(t, p, h, ell, 'direct' if off(base_t / h) else 'reciprocal')
                           if h else monomial_primitive(t, p - ell, use_complex))
                      for h, ell, v in residue if v)) / b

    return F


def w_power(x, c, d, n):
    return c + d * power(x, n)


def scale(e, x, m, n, k, constant):
    return power(e, m) if constant else power(e * x, m) * x / power(x, n) ** k


def source(a, b, c, d, e, n, m, p, q):
    return lambda x: power(e * x, m) * power(a + b * power(w_power(x, c, d, n), q), p)


def aligned(path, k, n, q, p, points, use_complex, e=None, c=None, a=None, b=None, d=None):
    e = D('1.17') if e is None else e
    a = D('2.4') if a is None else a
    b = D('0.36') if b is None else b
    c = (D('0.68') if path == 'S2' else D('1.2')) if c is None else c
    if d is None:
        d = D('1.05') if path == 'S2' else D('0.36')
        if k < 1 and path == 'S1' and q < 0 and c:
            d = -d
    m = k * n - 1
    constant = mp.isint(m) or (mp.im(e) == 0 and mp.re(e) > 0)
    W = lambda x: w_power(x, c, d, n)
    U = lambda x: power(W(x), q)
    T = lambda x: a + b * U(x)
    E = lambda x: scale(e, x, m, n, k, constant)
    f = source(a, b, c, d, e, n, m, p, q)
    K = n * d ** k
    if path == 'S1':
        j = int(1 / q)
        assert j * q == 1
        primitive = s1_terminal(j, k, c, a, b, p, use_complex)
        F = lambda x, base: E(x) * j / K * primitive(U(x), U(base))
    elif path == 'S+':
        def F(x, _base):
            z = -b / a * U(x)
            assert off(z)
            rho = power(T(x), p) / power(1 - z, p)
            total = 0
            for i in range(k):
                coeff = comb(k - 1, i) * (-c) ** (k - 1 - i)
                if coeff:
                    alpha = (i + 1) / q
                    assert not (mp.isint(alpha) and mp.re(alpha) <= 0)
                    total += coeff * W(x) ** (i + 1) / (i + 1) * mp.hyp2f1(-p, alpha, alpha + 1, z)
            return E(x) * rho / K * total
    else:
        assert k == 0 and q == -2

        def F(x, base):
            v, t = 1 / W(x), T(x)
            def pole_at(h):
                if not h:
                    return monomial_primitive(t, p - 1, use_complex)
                return pole(t, p, h, 1, 'direct' if off(T(base) / h) else 'reciprocal')

            first = pole_at(a) / 2
            if not c:
                return -E(x) * first / n
            z1, z2 = -b / a * v ** 2, c ** 2 * v ** 2
            assert off(z1) and off(z2)
            middle = c * v * power(t, p) / power(1 - z1, p) * mp.appellf1(D('.5'), -p, 1, D('1.5'), z1, z2)
            h = a + b / c ** 2
            last = -pole_at(h) / 2
            return -E(x) * (first + middle + last) / n

    for x in points:
        check(path, lambda z: F(z, x), f, x, use_complex)
        child = local_primitive(lambda w: (w - c) ** (k - 1) * power(a + b * power(w, q), p), W(x))
        check('S transfer', lambda z: E(z) * child(W(z)) / K, f, x, use_complex)
        if path == 'S2':
            child = local_primitive(lambda v: power(a + b * v*v, p) / (v*(1 - c*v)), 1 / W(x))
            check('S2 transfer', lambda z: -E(z) * child(1 / W(z)) / n, f, x, use_complex)


def quadratic(m, p, A, B, C, D1, points, use_complex, terminal=True):
    r = mp.sqrt(A)

    def u(x):
        radicand = A + B * x*x
        assert off(1 - radicand)
        return mp.sqrt(radicand)

    def y(x):
        radicand = u(x) + r
        assert off(1 - radicand)
        return x / mp.sqrt(radicand)

    h0, v0 = D(m - 1)/2, C + D1 * r
    H = lambda t: 2*r + B*t*t
    V = lambda t: v0 + D1 * B*t*t
    f = lambda x: x**m * power(C + D1*u(x), p)

    def F(x):
        t = y(x)
        z1, z2 = -B*t*t/(2*r), -D1*B*t*t/v0
        assert off(z1) and off(z2)
        rho = power(H(t), h0) * power(V(t), p) / (power(1-z1, h0) * power(1-z2, p))

        def term(j):
            alpha = D(j + 1) / 2
            return t**(j + 1) / (j + 1) * mp.appellf1(alpha, -h0, -p, alpha+1, z1, z2)

        return 2*rho*(r*term(m) + B*term(m+2))

    for x in points:
        child = local_primitive(lambda t: t**m * (r+B*t*t) * power(H(t), h0) * power(V(t), p), y(x))
        check('Q transfer', lambda z: 2*child(y(z)), f, x, use_complex)
        if terminal:
            check('QA', F, f, x, use_complex)


def linear(m, p, points, use_complex, constants=None):
    a, b, c, d = map(D, ('3.2', '.41', '1.8', '.34')) if constants is None else constants
    T = lambda x: a + b / (c + d*x)

    def F(x):
        z1, z2 = -d*x/c, -a*d*x/(a*c+b)
        assert off(z1) and off(z2)
        rho = power(T(x), p) / (power(1-z1, -p) * power(1-z2, p))
        return rho * power(x, m+1)/(m+1) * mp.appellf1(m+1, p, -p, m+2, z1, z2)

    for x in points:
        check('L', F, lambda z: power(z, m)*power(T(z), p), x, use_complex)


# ID labels associate a parameterized formula with a work shape. No answers
# or private corpus contents are needed to run this file.
S_CASES = (
    ('S1', 2, '-1', 'p', 1, ((25190, 2), (25192, 0), (25193, -1), (25194, -2))),
    ('S1', 2, '.5', '.5', 1, ((25225, -1), (25226, -2))),
    ('S1', 2, '.5', '-1.5', 1, ((25261, -1),)),
    ('S1', 'n', '-1', 'p', 1, ((25313, 0),)),
    ('S1', 'n', '-1', 'p', None, ((25329, 3), (25330, 2), (25332, 0), (25334, -2))),
    ('S2', 'n', '-2', 'p', None, ((25338, 0),)),
    ('S+', 'n', '1.5', 'p', None, ((25340, 3), (25341, 2), (25342, 1))),
    ('S1', 'n', '.5', 'p', None, ((25348, 1), (25351, -2))),
    ('S1', 'n', '-.5', 'p', None, ((25352, 3), (25353, 2), (25354, 1), (25356, -1))),
    ('S+', 'n', 'q', 'p', None, ((25358, 3), (25359, 2), (25360, 1))),
)
Q_CASES = (
    ('.5', ((25227, 2), (25228, 0), (25229, -2), (25230, -4), (25231, -6))),
    ('1.5', ((25238, 2), (25239, 0))),
    ('-.5', ((25252, 4), (25253, 2), (25254, 0))),
    ('-1.5', ((25262, 4), (25263, 2), (25264, 0), (25265, -2), (25266, -4))),
    ('p', ((25272, 4), (25273, 2), (25274, 0), (25275, -2), (25276, -4))),
)


def work_examples():
    ids = [25038]
    ids += [i for *_, rows in S_CASES for i, _ in rows]
    ids += [i for _, rows in Q_CASES for i, _ in rows]
    assert len(set(ids)) == len(ids) == 46
    if len(sys.argv) > 1:
        # Optional inventory check against an explicitly supplied work file.
        work = Path(sys.argv[1])
        if work.name != 'work.json':
            raise SystemExit('optional inventory input must be named work.json')
        data = json.loads(work.read_text())
        assert {item['id'] for item in data} == set(ids)
    for use_complex in (False, True):
        p = D('.37') + D('.14') * J if use_complex else D('.37')
        q = D('.71') + D('.09') * J if use_complex else D('.71')
        n = D('1.31') + D('.06') * J if use_complex else D('1.31')
        points = [D('.67'), D('.91'), D('1.19')]
        if use_complex:
            points = [x + y*J for x, y in zip(points, map(D, ('.21', '-.13', '.25')))]
        linear(D('.28') + (J/10 if use_complex else 0), p, points, use_complex)
        for route, n0, q0, p0, e, rows in S_CASES:
            for _, k in rows:
                aligned(route, k, n if n0 == 'n' else n0, q if q0 == 'q' else D(q0),
                        p if p0 == 'p' else D(p0), points, use_complex, e=e)
        for p0, rows in Q_CASES:
            for _, m in rows:
                samples = [points[0], -points[1], points[2] if m < 0 else D(0)]
                quadratic(m, p if p0 == 'p' else D(p0), D('1.7'), D('.43'), D('1.9'),
                          D('.27'), samples, use_complex)
    return len(ids)


def boundary_examples():
    p = D('.37')
    # Both pole letters over both fields, including direct/reciprocal overlap.
    for use_complex in (False, True):
        eta = J/7 if use_complex else 0
        for letter, points in (('direct', [D('.3'), D('.5'), D('.7')]),
                               ('reciprocal', [D('1.3'), D('1.5'), D('2.1')])):
            for t in points:
                for ell in (1, 3):
                    check('P ' + letter, lambda z: pole(z, p, D(1), ell, letter),
                          lambda z: power(z, p)/(z-1)**ell, t+eta, use_complex)
        for t in (D('.6')+eta, D('.9')+eta, D('1.2')+eta):
            check('log pole', lambda z: monomial_primitive(z, -1, use_complex), lambda z: 1/z, t, use_complex)
            check('log pole', lambda z: mp.log(-z), lambda z: 1/z, -t, use_complex)
            s = mp.sqrt(t)
            check('rational half-order transfer', lambda z: 2*(z-mp.atan(z)),
                  lambda z: 2*z*power(z*z, D('.5'))/(1+z*z), s, use_complex)
        aligned('S1', -1, 2, D('-.5'), p, [D('.6')+eta, D('.8')+eta, D('1.1')+eta], use_complex, c=D(0))
        aligned('S2', 0, D('1.3'), D(-2), p, [D('.6')+eta, D('.8')+eta, D('1.1')+eta], use_complex, c=D(0))
        # Ordinary positive lattice retains the regular origin.
        aligned('S1', 2, 2, D(-1), p, [eta/2, D(0), -D('.6')+eta], use_complex, e=D(-2))
        quadratic(0, p, D(0), D(1), D(2), D('.3'),
                  [D('.6')+eta, -D('.8')+eta, D('1.1')+eta], use_complex, terminal=False)
    # A nontrivial scale phase: separate principal powers would disagree.
    e = mp.exp(D('2.1') * J)
    angles = map(D, ('1.32', '1.4', '1.5'))
    pts = [mp.exp(theta*J) for theta in angles]
    exact = scale(e, pts[1], D(1)/3, D(4)/3, 1, False)
    assert abs(exact - power(e, D(1)/3)) > 1
    aligned('S+', 1, D(4)/3, D('.71'), p, pts, True, e=e)
    # Fixed complex root of a negative constant; only the Q transfer is claimed.
    quadratic(0, p, D(-1), D(2), D(2), D('.3'),
              [1+J/10, -1+J/9, 1-J/7], True, terminal=False)
    # Explicit cut and unsigned-coordinate counterexamples.
    assert not off(D('1.1')) and off(1/D('1.1'))
    assert mp.sqrt(D(-2)**2) == 2 and mp.sqrt(D(-2)**2) != -2
    assert mp.im(mp.sqrt(-1+J*STEP)) > 0 > mp.im(mp.sqrt(-1-J*STEP))
    # S2 artificial pole, with a positive, regular original outer base.
    c = D('.7')
    v = -1/c
    assert 1+c*v == 0 and 1-c*v == 2 and 2+v*v > 0
    V = lambda x: 1/(c-2*c*x)
    child = local_primitive(lambda w: power(2+w*w, p)/(w*(1-c*w)), v)
    check('S2 artificial pole, unsplit', lambda x: -child(V(x)),
          lambda x: power(2+V(x)**2, p)/x, D(1), False)
    # Either L letter can be cut while the other and the source are regular.
    for d, c, b, expected in ((2, -1, 3, (False, True)), (1, 1, -3, (True, False))):
        a, b, c, d = map(D, (2, b, c, d))
        assert a+b/(c+d) > 0
        assert (off(-d/c), off(-a*d/(a*c+b))) == expected
    # Q can have a real source off the proposed chart or its Appell charts.
    assert -1+2*D(1)**2 > 0
    u = mp.sqrt(1 + D(2)**2)
    assert u-2 > 0 and not off((u-1)/(2-1))
    # A regular source can still meet a resonant normalized Gauss parameter.
    q, W = D('-0.25'), D(2)
    assert 2+power(W, q) > 0 and mp.isint(1/q) and 1/q <= 0
    # A vanishing lower coefficient is skipped, even if its letter resonates.
    aligned('S+', 3, 2, D(-2), p, [D('.6'), D('.9')], False, c=D(0))


if __name__ == '__main__':
    count = work_examples()
    boundary_examples()
    print(f'{count} work IDs at three real and three complex points each; '
          f'{sum(checks.values())} derivative comparisons (mpmath {mp.__version__})')
    for label, count in sorted(checks.items()):
        print(f'  {label}: {count}')
