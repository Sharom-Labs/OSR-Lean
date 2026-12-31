#!/usr/bin/env python3
"""B4 with real repeated quadratics and based complex logarithms."""
import mpmath as mp
import sympy as sp

mp.mp.dps = 65
v = sp.Symbol('v')
back = 2*v/(1-v*v)
R = sp.cancel(2/(1-v*v)*(back+2)/(back*back+sp.Rational(4, 3))**2)
# Extract the linear numerators for whole quadratic powers and verify their sum.
parts = sp.Add.make_args(sp.apart(R, v))
assert len(parts) == 4
assert sp.cancel(sum(parts)-R) == 0
assert {sp.degree(sp.denom(z), v) for z in parts} == {2, 4}


def num(z):
    return mp.mpf(str(sp.N(z, 65)))


def quadratic_primitive(v0, a, b, A, B, n):
    t = v0-a
    Q = t*t+b*b
    if n == 0:
        return A/2*mp.log(Q)+B/b*mp.atan(t/b)
    return (-A/(2*n*Q**n)+B*t/(2*n*b*b*Q**n)
            - quadratic_primitive(v0, a, b, 0, B*(1-2*n)/(2*n*b*b), n-1))


quadratics = (v*v+v+1, v*v-v+1)
real_terms = []
for term in parts:
    poly = sp.Poly(sp.denom(term), v)
    Q = next(q for q in quadratics if poly.rem(sp.Poly(q, v)).is_zero)
    n = poly.degree()//2
    numerator = sp.cancel(term*Q**n)
    assert sp.degree(numerator, v) <= 1
    a = -sp.Poly(Q, v).nth(1)/2
    A, B = numerator.diff(v), numerator.subs(v, a)
    real_terms.append((num(a), mp.sqrt(3)/2, num(A), num(B), n-1))


def real_primitive(v0):
    return sum(quadratic_primitive(v0, *term) for term in real_terms)


# The complex partial fractions use the same rational coefficient, but
# combine each simple term only after normalizing its logarithm at v0.
complex_terms = []
N = sp.cancel(R*sp.prod(q*q for q in quadratics))
for Q in quadratics:
    other = next(q for q in quadratics if q != Q)
    for z in sp.solve(Q, v):
        T = N/((v+z+sp.Poly(Q, v).nth(1))**2*other**2)
        C1, C2 = (sp.simplify(f.subs(v, z)) for f in (T.diff(v), T))
        mpc = lambda z: mp.mpc(*(num(w) for w in z.as_real_imag()))
        complex_terms.append((mpc(z), mpc(C1), mpc(C2)))
assert all(C1 != 0 for _, C1, _ in complex_terms)
rat = sp.lambdify(v, R, 'mpmath')


def y(t):
    return mp.sqrt(1+t*t)


def coord(t):
    return (y(t)-1)/t


def source(t):
    return (t+2)/(t*t+mp.mpf(4)/3)**2/y(t)


for t in (mp.mpf('-1.1'), mp.mpf('0.7')):
    assert abs(mp.diff(real_primitive, coord(t))-rat(coord(t))) < mp.mpf('1e-55')
    assert abs(mp.diff(lambda w: real_primitive(coord(w)), t)-source(t)) < mp.mpf('1e-55')

for t in (mp.mpc('0.7', '0.3'), mp.mpc('-1.1', '0.4')):
    v0 = coord(t)

    def primitive(w):
        return sum(C1*mp.log((w-z)/(v0-z))-C2/(w-z) for z, C1, C2 in complex_terms)

    direction = mp.mpc(2, 1)
    assert abs(mp.diff(primitive, v0, direction=direction)-rat(v0)) < mp.mpf('1e-55')
    assert abs(mp.diff(lambda w: primitive(coord(w)), t, direction=direction)-source(t)) < mp.mpf('1e-55')
    # The same logarithm anchors and secant work at a nearby point.
    w = t+mp.mpc('0.013', '0.017')
    assert abs(mp.diff(lambda x: primitive(coord(x)), w, direction=direction)-source(w)) < mp.mpf('1e-55')
print('B4 secant conic: whole real quadratics and fixed based complex logs checked')


# The regular extension of x²/(sqrt(x²)*sqrt(1+x²)*sqrt(4+x²))
# is continuous at zero. Its conic primitive requires opposite signs.
def joined(t):
    return mp.sign(t)*mp.log((mp.sqrt(1+t*t)+mp.sqrt(4+t*t))/3)


for t in map(mp.mpf, ('-0.2', '0', '0.2')):
    expected = abs(t)/(mp.sqrt(1+t*t)*mp.sqrt(4+t*t))
    assert abs(mp.diff(joined, t)-expected) < mp.mpf('1e-55')
print('B4 signed conic at zero: derivative checked on both sides and at the join')

# Even source weight 2 and zero-intercept order -1/2. The proportional
# case leaves a rational coefficient; the constant-factor case a conic line.
for d, base in ((4, lambda t: mp.log(1+t*t)/4),
                (0, lambda t: (mp.sqrt(1+t*t)-1)/2)):
    for t in map(mp.mpf, ('-0.2', '0', '0.2')):
        actual = mp.diff(lambda w: mp.sign(w)*base(w), t)
        expected = abs(t)/(mp.sqrt(1+t*t)*mp.sqrt(4+d*t*t))
        assert abs(actual-expected) < mp.mpf('1e-55')

# Dropping the nonnegative net-order test allows an unbounded source:
# weight zero and order -1/2 give a factor 1/|x| instead of |x|.
for n in (2, 4, 8):
    t = mp.mpf(10)**(-n)
    assert 1/(t*mp.sqrt(1+t*t)*mp.sqrt(4+t*t)) > 1/(3*t)
print('B4 zero-intercept family: proportional and constant cases plus singular-order witness checked')
