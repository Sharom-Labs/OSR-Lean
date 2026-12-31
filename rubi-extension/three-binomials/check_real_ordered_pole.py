#!/usr/bin/env python3
"""Check the original-variable moment with three ordered exterior branches."""
import mpmath as mp

mp.mp.dps = 65


def primitive(x, a, b, c, d, e, f):
    delta, theta, gamma = a*f-b*e, b*c-a*d, c*f-d*e
    ell = theta/gamma
    n, k = b/(f*ell), a/(e*ell)
    w = mp.sqrt(ell)*mp.sqrt(e+f*x*x)/mp.sqrt(a+b*x*x)
    phi = mp.asin(w)
    return (x/mp.sqrt(x*x))*((delta/f)*mp.ellippi(n, phi, k)-a*mp.ellipf(phi, k))/(b*mp.sqrt(-e*theta))


def first_kind(x, a, b, c, d, e, f):
    theta, gamma = b*c-a*d, c*f-d*e
    ell = theta/gamma
    phi = mp.asin(mp.sqrt(ell)*mp.sqrt(e+f*x*x)/mp.sqrt(a+b*x*x))
    return (x/mp.sqrt(x*x))*mp.ellipf(phi, a/(e*ell))/mp.sqrt(-e*theta)


def second_kind(x, a, b, c, d, e, f):
    delta, theta, gamma = a*f-b*e, b*c-a*d, c*f-d*e
    ell = theta/gamma
    phi = mp.asin(mp.sqrt(ell)*mp.sqrt(e+f*x*x)/mp.sqrt(a+b*x*x))
    return (x/mp.sqrt(x*x))*mp.ellipe(phi, a/(e*ell))/((delta/(-e))*mp.sqrt(-e*theta))


def radicands(x, a, b, c, d, e, f):
    return a+b*x*x, c+d*x*x, e+f*x*x


def source(x, *args):
    u, v, w = radicands(x, *args)
    return x*x/(mp.sqrt(u)*mp.sqrt(v)*mp.sqrt(w))


# For all-negative intercepts, the ordered root squares are 1 < 2 < 4.
args = tuple(map(mp.mpf, (-2, 1, -1, 1, -4, 1)))
a, b, c, d, e, f = args
assert e < 0 and b != 0 and a*f-b*e > 0 and b*c-a*d > 0
for x in map(mp.mpf, ('-3.1', '-2.2', '2.2', '3.1')):
    assert abs(mp.diff(lambda z: primitive(z, *args), x)-source(x, *args)) < mp.mpf('1e-55')
    assert abs(mp.diff(lambda z: first_kind(z, *args), x)-source(x, *args)/x**2) < mp.mpf('1e-55')

# Dropping one guard at a time admits one of the explicit zero denominators
# or a singular elliptic kernel, although all source radicands stay positive.
for witness in ((1, 1, 2, 1, 0, 1), (1, 0, 5, -1, -1, 1),
                (-4, 1, -1, 1, -4, 1), (-2, 1, -2, 1, -4, 1)):
    a, b, c, d, e, f = witness
    assert min(radicands(mp.mpf('2.1'), *witness)) > 0
    assert sum((e < 0, b != 0, a*f-b*e > 0, b*c-a*d > 0)) == 3

# FreeQ is needed even with all four numerical comparisons holding locally.
x = mp.mpf(4)
varying_args = (-5, x, -1, 1, -9, 1)
assert abs(mp.diff(lambda z: primitive(z, -5, z, -1, 1, -9, 1), x)
           -source(x, *varying_args)) > mp.mpf('1e-5')

# The conditions are not sufficient over C. The three source bases are
# positive at z=2i but z² is on the cut.
assert radicands(2j, -2, -1, -5, -2, -1, -1) == (2, 3, 3)
print('Ordered exterior moment: both real components and every guard checked')

# The first kind needs no b != 0 guard. It also needs an independent
# FreeQ witness: varying the chart parameters changes its derivative.
x = mp.mpf('2.1')
flat = (1, 0, 5, -1, -1, 1)
assert abs(mp.diff(lambda z: first_kind(z, *flat), x)-source(x, *flat)/x**2) < mp.mpf('1e-55')
x = mp.mpf(4)
assert abs(mp.diff(lambda z: first_kind(z, -5, z, -1, 1, -9, 1), x)
           -source(x, *varying_args)/x**2) > mp.mpf('1e-5')
print('Ordered exterior first kind: both real components and zero denominator-radical slope checked')

for case in (args, flat):
    for x in map(mp.mpf, ('-2.1', '2.1')):
        assert abs(mp.diff(lambda z: second_kind(z, *case), x)
                   -source(x, *case)/radicands(x, *case)[0]) < mp.mpf('1e-55')
x = mp.mpf(4)
assert abs(mp.diff(lambda z: second_kind(z, -5, z, -1, 1, -9, 1), x)
           -source(x, *varying_args)/radicands(x, *varying_args)[0]) > mp.mpf('1e-5')
print('Ordered exterior second kind: both real components and zero denominator-radical slope checked')
