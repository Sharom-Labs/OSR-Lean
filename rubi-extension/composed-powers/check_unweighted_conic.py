#!/usr/bin/env python3
"""Check the signed conic rules without a power of the variable, also at the origin."""
from collections import Counter
import random

import mpmath as mp

mp.mp.dps = 40
STEP = mp.mpf('1e-12')
rng = random.Random(30)
seen = Counter()


def on_cut(z):
    return abs(mp.im(z)) < mp.mpf('1e-20') and mp.re(z) <= 0


def close(result, x, want, directions):
    for h in directions:
        h *= STEP
        assert abs((result(x+h)-result(x-h))/(2*h)-want) < mp.mpf('1e-14')*(1+abs(want)), (x, want)


for k in range(1500):
    is_real = k % 2 == 0
    draw = (lambda: mp.mpf(rng.uniform(-3, 3))) if is_real else (lambda: mp.mpc(rng.uniform(-3, 3), rng.uniform(-3, 3)))
    a, b, c, d, p, x = (draw() for _ in range(6))
    if k % 5 == 0:
        p = mp.mpf(rng.randint(-3, 3))
    if k % 7 == 0:
        x = mp.mpf(0)
    if is_real and (a < 0 or a+b*x*x < 0):
        continue
    r, u = mp.sqrt(a), mp.sqrt(a+b*x*x)
    v0 = c+d*r
    if on_cut(a+b*x*x) or on_cut(u+r) or c+d*u == 0 or on_cut(c+d*u) and not mp.isint(p):
        continue
    want = (c+d*u)**p
    directions = (1,) if is_real else (1, 1j)
    chart = lambda t: t/mp.sqrt(mp.sqrt(a+b*t*t)+r)
    y0 = chart(x)
    child = lambda y: (r+b*y*y)*(v0+d*b*y*y)**p/mp.sqrt(2*r+b*y*y)
    primitive = lambda y: (y-y0)*(child(y0)+4*child((y0+y)/2)+child(y))/6
    close(lambda t: 2*primitive(chart(t)), x, want, directions)
    seen['conic', 'real' if is_real else 'complex', 'origin' if x == 0 else 'away'] += 1

    def arguments(y):
        return -(b/(2*r))*y*y, -(d*b/v0)*y*y

    if max(map(abs, arguments(y0))) > 0.7 or seen['appell', is_real, x == 0] >= 15:
        continue

    def closed(t):
        y = chart(t)
        z1, z2 = arguments(y)
        return 2*((v0+d*b*y*y)**p*mp.sqrt(1-z1)/(mp.sqrt(2*r+b*y*y)*(1-z2)**p))*(
            r*y*mp.appellf1(.5, .5, -p, 1.5, z1, z2)+b*y**3/3*mp.appellf1(1.5, .5, -p, 2.5, z1, z2))

    close(closed, x, want, directions)
    seen['appell', is_real, x == 0] += 1
print('Signed conic without a power of x:', dict(seen))
