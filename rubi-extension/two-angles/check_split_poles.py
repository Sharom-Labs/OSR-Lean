"""Check the partial fractions of two poles of one speed (4.7, the rules AtOnce) at random points.

Run with mpmath: python rubi-extension/two-angles/check_split_poles.py
"""
import random
from math import comb

from mpmath import cos, cot, mp, mpc, mpf, sin, tan

mp.dps = 40
random.seed(8)


def number(real):
    r = mpf(random.randint(-30, 30)) / 11
    return r if real else mpc(r, mpf(random.randint(-20, 20)) / 11)


def poles(prefactor, power, order, other, ratio, denominator, odd):
    """The terms with a pole of one denominator, as the rule writes them."""
    for j in range(1, order+1):
        coefficient = 0
        for l in range((order-j)//2 + 1):
            k = order-j-2*l
            coefficient += (comb(other+k-1, k) * (1 if k == 0 else ratio**k)
                            * comb((other+k+1)//2 + l-1, l))
        yield prefactor**power * coefficient * (odd if (order+other-j) % 2 else 1) * denominator**(-j)


def main():
    count = {}
    while sum(count.values()) < 1200:
        real, kind = random.random() < .5, random.choice(('sines', 'cosines', 'sine and cosine'))
        a, c, y = (number(real) for _ in range(3))
        r, s = random.randint(1, 7), random.randint(1, 7)
        if kind == 'sines':
            first, second, p = (sin(a+y), cos(a+y)), (sin(c+y), cos(c+y)), sin(a-c)
        elif kind == 'cosines':
            first, second, p = (cos(a+y), -sin(a+y)), (cos(c+y), -sin(c+y)), sin(a-c)
        else:
            first, second, p = (sin(a+y), cos(a+y)), (cos(c+y), -sin(c+y)), -cos(a-c)
        if min(map(abs, (first[0], second[0], p))) < mpf(1)/10:
            continue
        q = -tan(a-c) if kind == 'sine and cosine' else cot(a-c)
        parts = [*poles(-1/p, s, r, s, q, *first), *poles(1/p, r, s, r, -q, *second)]
        want = first[0]**-r * second[0]**-s
        assert abs(sum(parts)-want) < mpf(10)**-25 * (abs(want)+sum(map(abs, parts))), (kind, a, c, y, r, s)
        key = kind + (', real' if real else ', complex')
        count[key] = count.get(key, 0) + 1
    print('partial fractions of two poles:', dict(sorted(count.items())))


if __name__ == '__main__':
    main()
