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


def fourth_moment(x, a, b, c, d, e, f):
    factors = (a, b, c, d, e, f)
    u, v, w = radicands(x, *factors)
    y = mp.sqrt(u)*mp.sqrt(v)*mp.sqrt(w)
    delta, theta = a*f-b*e, b*c-a*d
    return (b*x*y/u - b*c*e*first_kind(x, *factors)
            - (b*(c*f+d*e)+a*d*f)*primitive(x, *factors)
            - delta*theta*second_kind(x, *factors))/(2*b*d*f)


def fourth_guards(a, b, c, d, e, f):
    return e < 0, b != 0, d != 0, a*f-b*e > 0, b*c-a*d > 0


assert all(fourth_guards(*args))
for x in map(mp.mpf, ('-3.1', '-2.2', '2.2', '3.1')):
    assert abs(mp.diff(lambda z: fourth_moment(z, *args), x)-x*x*source(x, *args)) < mp.mpf('1e-55')

# Each witness fails just one numerical condition on a regular real source.
for skip, witness in enumerate(((1, 1, 2, 1, 0, 1), (1, 0, 5, -1, -1, 1),
                                (1, 1, 2, 0, -1, 1), (-4, 1, -1, 1, -4, 1),
                                (-2, 1, -2, 1, -4, 1))):
    assert min(radicands(mp.mpf('2.1'), *witness)) > 0
    assert [i for i, g in enumerate(fourth_guards(*witness)) if not g] == [skip]
x = mp.mpf(4)
assert abs(mp.diff(lambda z: fourth_moment(z, -5, z, -1, 1, -9, 1), x)
           -x*x*source(x, *varying_args)) > mp.mpf('1e-5')
print('Ordered exterior quartic moment: both real components and every guard checked')

# Close the degree-six recurrence on the same specialization. This checks
# the formula obtained from its three children, not dispatcher order.
def sixth_moment(x):
    u, v, w = radicands(x, *args)
    y = mp.sqrt(u)*mp.sqrt(v)*mp.sqrt(w)
    return (x*y + 8*first_kind(x, *args) - 28*primitive(x, *args) + 21*fourth_moment(x, *args))/4


for x in map(mp.mpf, ('-3.1', '-2.2', '2.2', '3.1')):
    assert abs(mp.diff(sixth_moment, x)-x**4*source(x, *args)) < mp.mpf('1e-55')
print('Degree-six recurrence: all three children closed on the ordered specialization')


# The first negative even moment must cross zero in the recurrence; its
# nonzero children have orders two and four on this specialization.
def inverse_square_moment(x):
    u, v, w = radicands(x, *args)
    y = mp.sqrt(u)*mp.sqrt(v)*mp.sqrt(w)
    return (y/x + 7*primitive(x, *args) - 2*fourth_moment(x, *args))/8


for x in map(mp.mpf, ('-3.1', '-2.2', '2.2', '3.1')):
    assert abs(mp.diff(inverse_square_moment, x)-source(x, *args)/x**4) < mp.mpf('1e-55')
print('Inverse-square recurrence: both nonzero children closed on the ordered specialization')


# Raise the U pole and lower the positive V order before the monomial
# recurrences. On this specialization the raise coefficients are
# K=4 and R=6-15*x²+4*x⁴; the V numerator gives -J_m+J_(m+2).
def mixed_half_orders(x):
    u, v, w = radicands(x, *args)
    j0 = first_kind(x, *args)
    j2 = primitive(x, *args)
    j4 = fourth_moment(x, *args)
    j6 = sixth_moment(x)
    boundary = x*mp.sqrt(v*w)*v/mp.sqrt(u)
    return (boundary - 6*(-j0+j2) + 15*(-j2+j4) - 4*(-j4+j6))/4


for x in map(mp.mpf, ('-3.1', '-2.2', '2.2', '3.1')):
    u, v, w = radicands(x, *args)
    assert abs(mp.diff(mixed_half_orders, x)-mp.sqrt(v)/(u*mp.sqrt(u)*mp.sqrt(w))) < mp.mpf('1e-55')
print('Mixed half-orders: binomial steps and all resulting even moments checked')


# One and two negative intercepts; in both examples there is also an
# upper endpoint from a negative slope. List the factors out of order.
for factors in (((-4, 1), (9, -1), (1, 1)), ((-4, 1), (9, -1), (-2, 1))):
    edge = max((factor for factor in factors if factor[0] < 0), key=lambda p: -p[0]/p[1])
    u, v = (factor for factor in factors if factor != edge)
    if u[1]*v[0]-u[0]*v[1] < 0:
        u, v = v, u
    mixed = tuple(map(mp.mpf, (*u, *v, *edge)))
    assert all(fourth_guards(*mixed))
    for x in map(mp.mpf, ('-2.8', '-2.1', '2.1', '2.8')):
        assert min(radicands(x, *mixed)) > 0
        for formula, target in (
            (first_kind, source(x, *mixed)/x**2),
            (primitive, source(x, *mixed)),
            (second_kind, source(x, *mixed)/radicands(x, *mixed)[0]),
            (fourth_moment, x**2*source(x, *mixed)),
        ):
            assert abs(mp.diff(lambda z: formula(z, *mixed), x)-target) < mp.mpf('1e-55')
print('Mixed intercept and slope signs: endpoint binding and all exterior terminal derivatives checked')


def branch_pole(x, a, b, c, d, e, f):
    factors = (a, b, c, d, e, f)
    return (first_kind(x, *factors)-b*second_kind(x, *factors))/a


def branch_pole_source(x, *factors):
    u, v, w = radicands(x, *factors)
    return 1/(u*mp.sqrt(u)*mp.sqrt(v)*mp.sqrt(w))


def branch_guards(a, b, c, d, e, f):
    return e < 0, a*f-b*e > 0, b*c-a*d > 0, a != 0


for case in (args, flat):
    assert all(branch_guards(*case))
    for x in map(mp.mpf, ('-2.1', '2.1')):
        assert abs(mp.diff(lambda z: branch_pole(z, *case), x)-branch_pole_source(x, *case)) < mp.mpf('1e-55')
for skip, witness in enumerate(((1, 1, 2, 1, 0, 1), (-4, 1, -1, 1, -4, 1),
                                (-2, 1, -2, 1, -4, 1), (0, 1, 1, 1, -1, 1))):
    assert min(radicands(mp.mpf('2.1'), *witness)) > 0
    assert [i for i, ok in enumerate(branch_guards(*witness)) if not ok] == [skip]
x = mp.mpf(4)
assert abs(mp.diff(lambda z: branch_pole(z, -5, z, -1, 1, -9, 1), x)
           -branch_pole_source(x, *varying_args)) > mp.mpf('1e-5')
print('Ordered exterior branch pole: both real components and every guard checked')
