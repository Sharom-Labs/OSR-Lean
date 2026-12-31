#!/usr/bin/env python3
"""Check the factors and partial fractions of an integer trinomial power.

`(d+e*x^2)^q*(a+b*x^2+c*x^4)^p` with a negative integer `p` goes through
`FactorInteger...` of 1.2.2.3 and then, repeatedly, `SplitThreeBinomialPoles` of 1.1.2.5.
This script applies the two written steps and compares the integrand with the sum of what is left.
Each residual must have only one integer pole, for which released 1.1.2.3 and 1.1.2.5 have rules.
"""
import random

from mpmath import mp, mpc, mpf, sqrt

mp.dps = 40
random.seed(12)


def number(real):
    r = mpf(random.randint(-40, 40)) / 8
    return r if real else r + 1j * mpf(random.randint(-40, 40)) / 8


def split(scale, A, B, p, q):
    """Yield (coefficient, binomial, order) with one integer pole each."""
    if p == 0:
        yield scale, B, q
    elif q == 0:
        yield scale, A, p
    else:
        (a, b), (c, d) = A, B
        det = a * d - b * c
        yield from split(scale * d / det, A, B, p + 1, q)
        yield from split(-scale * b / det, A, B, p, q + 1)


def main():
    count = {}
    while sum(count.values()) < 400:
        real, literal = random.random() < .5, random.random() < .4
        a, b, c, d, e, x = (number(real) for _ in range(6))
        b = 0 if literal else b
        p, q = -random.randint(1, 4), random.choice((mpf(-1) / 2, mpf(-3) / 2, mpf(1) / 2, mpf(2) / 7))
        disc = b * b - 4 * a * c
        quartic, radicand = a + b * x**2 + c * x**4, d + e * x**2
        if min(map(abs, (c, disc, quartic, radicand))) < mpf(1) / 8 or (real and radicand < 0):
            continue
        s = sqrt(mpc(disc))
        terms = list(split((4 * c) ** (-p), (b + s, 2 * c), (b - s, 2 * c), p, p))
        assert all(order < 0 for _, _, order in terms)
        weight = mpc(radicand) ** q
        want = weight * quartic**p
        got = sum(k * weight * (u + v * x**2) ** order for k, (u, v), order in terms)
        assert abs(got - want) < mpf(10) ** -20 * (1 + abs(want)), (a, b, c, d, e, p, q, x)
        key = ('real' if real else 'complex', 'negative discriminant' if real and disc < 0 else 'other')
        count[key] = count.get(key, 0) + 1
    print('factored and separated integer powers:', count)


if __name__ == '__main__':
    main()
