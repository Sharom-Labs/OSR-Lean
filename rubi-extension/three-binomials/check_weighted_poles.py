#!/usr/bin/env python3
"""Check the B5 weighted split and two one-pole primitives."""
from functools import lru_cache

import mpmath as mp
import sympy as sp

from check_rubi_agreement import rubi, term, written_rules

mp.mp.dps = 50


def check(primitive, integrand, points):
    for x in points:
        got = mp.diff(primitive, x, direction=1+1j if isinstance(x, mp.mpc) else 1)
        want = integrand(x)
        assert abs(got - want) < mp.mpf('1e-40') * (1 + abs(want)), (x, got, want)


# B5 specializations of the three symbolic-order work rows. The first
# recursion is the written pair split; only the final oracle uses cancel.
u = sp.Symbol('u')
U, V, N = 1 + u, 2 + u, 1 + 2*u


def weighted_split(p, q):
    if p and q:
        return weighted_split(p, q - 1) - weighted_split(p - 1, q)
    if p:
        return -1/U**p + 2/U**(p-1)
    if q:
        return -3/V**q + 2/V**(q-1)
    return N


def pole_primitive(x, r, j, reciprocal=False):
    m = mp.mpf('0.5')
    w = (2*x)**m
    if reciprocal:
        n = 1 - 2*j
        b = -(m+n)/2
        return x**n*w*mp.hyp2f1(j, b, b+1, r/x**2)/(m+n)
    b = (m+1)/2
    return mp.mpf(-r)**(-j)*x*w*mp.hyp2f1(j, b, b+1, x**2/r)/(m+1)


for q, (a, b) in enumerate((((-3, 3, -1), (3, 0, 0)),
                             ((-7, 4, -1), (7, 3, 0)),
                             ((-12, 5, -1), (12, 7, 3))), 1):
    split = sum(c/D**j for D, coefs in ((U, a), (V, b)) for j, c in enumerate(coefs, 1))
    assert sp.cancel(weighted_split(3, q) - split) == 0
    assert sp.cancel(split - N/(U**3*V**q)) == 0

    def weighted_primitive(x, reciprocal=False):
        return sum(c*pole_primitive(x, r, j, reciprocal)
                   for r, coefs in ((-1, a), (-2, b)) for j, c in enumerate(coefs, 1) if c)

    def weighted_source(x):
        return (2*x)**mp.mpf('0.5')*(1+2*x*x)/((1+x*x)**3*(2+x*x)**q)

    check(weighted_primitive, weighted_source, [mp.mpf('0.4'), mp.mpc('0.4', '0.3')])
    check(lambda x: weighted_primitive(x, True), weighted_source, [mp.mpc(0, 2)])

for j in range(1, 4):
    check(lambda x: pole_primitive(x, 1, j, True),
          lambda x: (2*x)**mp.mpf('0.5')/(x*x-1)**j, [mp.mpf('1.5')])
print('B5: three exact work-row specializations and 12 weighted derivative checks passed')

# A constant factor, a zero intercept, and a repeated nonzero pole.
assert sp.apart(3/(u*(1-u)**2), u) == 3/u - 3/(u-1) + 3/(u-1)**2


def mixed_primitive(x, reciprocal=False):
    m = mp.mpf('0.5')
    zero_pole = (2*x)**m/(x*(m-1))
    return 3*(zero_pole - pole_primitive(x, 1, 1, reciprocal)
              + pole_primitive(x, 1, 2, reciprocal))


def mixed_source(x):
    return 3*(2*x)**mp.mpf('0.5')/(x*x*(1-x*x)**2)


check(mixed_primitive, mixed_source, [mp.mpf('0.4'), mp.mpc('0.4', '0.3')])
check(lambda x: mixed_primitive(x, True), mixed_source, [mp.mpf('1.5')])

# Released §1.1.2.2 #39 uses the shifted power, not a split of (2*x)^m.
for x in (mp.mpf('0.4'), mp.mpc('0.4', '0.3')):
    m = mp.mpf('0.5')
    for j in range(1, 4):
        released = (2*x)**(m+1)/(2*(m+1))*mp.hyp2f1(j, (m+1)/2, (m+3)/2, x*x)
        assert abs(released - (-1)**j*pole_primitive(x, 1, j)) < mp.mpf('1e-45')
print('B5: mixed constant, zero-pole and repeated-pole split and released direct terminal checked')

# Three genuine poles: the third factor is not an affine numerator.
# Check the first literal Rubi split with m still symbolic, then iterate
# that same pair recurrence until each summand has only one pole.

rules = {name: rubi(src) for name, src in written_rules()
         if name in ('SplitWeightedQuadraticPoles', 'SplitWeightedTwoQuadraticPoles')}
rule = rules['SplitWeightedQuadraticPoles']
x, m = sp.symbols('x m')
env = dict(x=x, m=m, g=2, a=1, b=1, c=2, d=1, e=3, f=1, p=-2, q=-1, r=-2)
children = {name: term(t, env) for name, t in rule['integrals']}
assert sp.cancel(term(rule['result'], env | children)-term(rule['body'], env)) == 0


def split_three(counts):
    active = [i for i, p in enumerate(counts) if p]
    if len(active) == 1:
        i, = active
        return 1/(u+i+1)**counts[i]
    i, j = active[:2]
    bindings = dict(x=x, m=m, g=2, a=i+1, b=1, c=j+1, d=1, p=-counts[i], q=-counts[j])
    if len(active) == 3:
        k = active[2]
        bindings |= dict(e=k+1, f=1, r=-counts[k])
        rule = rules['SplitWeightedQuadraticPoles']
    else:
        rule = rules['SplitWeightedTwoQuadraticPoles']
    children = {name: term(v, bindings) for name, v in rule['integrals']}
    assert sp.cancel(term(rule['result'], bindings | children)-term(rule['body'], bindings)) == 0
    left, right = list(counts), list(counts)
    left[i] -= 1
    right[j] -= 1
    assert sum(left) == sum(right) == sum(counts)-1
    return (split_three(left)-split_three(right))/(i-j)


coeffs = ((-sp.S.Half, sp.Rational(1, 4)), (1,), (-sp.S.Half, -sp.Rational(1, 4)))
split = sum(c/(u+i+1)**(j+1) for i, cs in enumerate(coeffs) for j, c in enumerate(cs))
assert sp.cancel(split_three((2, 1, 2))-split) == 0
assert sp.cancel(split-1/((1+u)**2*(2+u)*(3+u)**2)) == 0


def three_pole(x):
    return sum(mp.mpf(str(c))*pole_primitive(x, -(i+1), j+1)
               for i, cs in enumerate(coeffs) for j, c in enumerate(cs))


check(three_pole, lambda x: (2*x)**mp.mpf('0.5')/((1+x*x)**2*(2+x*x)*(3+x*x)**2),
      [mp.mpf('0.4'), mp.mpc('0.4', '0.3')])
print('B5: written three-pole recurrence, exact split and two terminal derivative checks passed')

# Leave every coefficient and the scaled monomial symbolic in the three
# work rows. Compute the recurrence coefficients separately from the
# local Taylor coefficients at U=0 and V=0.

A, B, a, b, c, d, g = sp.symbols('A B a b c d g', nonzero=True)
D = sp.Symbol('D', nonzero=True)  # ad-bc, kept as one coefficient
M, K = A*b-B*a, A*d-B*c


@lru_cache(None)
def symbolic_split(p, q):
    if q == 0:
        return {('U', p): M/b, ('U', p-1): B/b}
    if p == 0:
        return {('V', q): K/d, ('V', q-1): B/d}
    left = symbolic_split(p-1, q)
    right = symbolic_split(p, q-1)
    return {key: sp.expand((d*left.get(key, 0)-b*right.get(key, 0))/D)
            for key in left.keys() | right.keys()}


def taylor_coeff(order, index, ratio, const):
    terms = const*sp.binomial(order+index-1, index)*ratio**index
    if index:
        terms += B*sp.binomial(order+index-2, index-1)*ratio**(index-1)
    return terms


def compare_literal(name, bindings):
    rule = rules[name]
    children = {name: term(v, bindings) for name, v in rule['integrals']}
    assert sp.cancel((term(rule['result'], bindings | children)-term(rule['body'], bindings))/(g*x)**m) == 0


rules['SplitWeightedQuadraticNumerator'] = next(rubi(src) for name, src in written_rules()
                                                if name == 'SplitWeightedQuadraticNumerator')
for q in range(1, 4):
    bindings = dict(x=x, m=m, g=g, a=a, b=b, c=c, d=d, e=A, f=B, p=-3, q=-q, r=1)
    compare_literal('SplitWeightedQuadraticPoles', bindings)
    compare_literal('SplitWeightedQuadraticNumerator', dict(x=x, m=m, g=g, A=A, B=B, a=a, b=b, p=-3))
    compare_literal('SplitWeightedQuadraticNumerator', dict(x=x, m=m, g=g, A=A, B=B, a=c, b=d, p=-q))
    s = symbolic_split(3, q)
    for j in range(1, 4):
        coeff = b**(q-1)*(-D)**(-q)*taylor_coeff(q, 3-j, d/D, M)
        assert sp.expand(s.get(('U', j), 0)-coeff) == 0
    for j in range(1, q+1):
        coeff = d**2/D**3*taylor_coeff(3, q-j, -b/D, K)
        assert sp.expand(s.get(('V', j), 0)-coeff) == 0
    assert sp.expand(s.get(('U', 0), 0)+s.get(('V', 0), 0)) == 0
    # Global identity after clearing poles. Change variables to U to
    # enforce V=(dU-D)/b and N=(M+BU)/b without expanding D.
    v = (d*u-D)/b
    num = (M+B*u)/b
    cleared = sum(coef*u**(3-(j if side == 'U' else 0))*v**(q-(j if side == 'V' else 0))
                  for (side, j), coef in s.items())
    assert sp.expand((cleared-num).subs(c, (a*d-D)/b)) == 0
print('B5: exact recurrence and independent pole coefficients for all three unspecialized work rows passed')

# Reciprocal in the written binomial, including a negative slope and
# a scaled source power whose principal branch must not be distributed.
for a, b, g, m, k, x0 in (
    (1, -1, 1, mp.mpf('0.5'), 1, mp.mpf('1.5')),
    (mp.mpc(1, 1), mp.mpc(-2, 1), mp.mpc(1, -1), mp.mpc('0.3', '0.2'), 2,
     mp.mpc('1.5', '0.4')),
):
    j = 1 - 2*k
    q = -(m+j)/2
    z = lambda x: -a/(b*x*x)
    assert mp.im(z(x0)) != 0 or mp.re(z(x0)) < 1
    check(lambda x: b**(-k)*(x**j*(g*x)**m*mp.hyp2f1(k, q, q+1, z(x))/(m+j)),
          lambda x: (g*x)**m*(a+b*x*x)**(-k), [x0])
assert 1/mp.mpf('0.5')**2 > 1 > 1/mp.mpf('1.5')**2
assert -(1+(1-2*1))/2 == 0
print('B5 written reciprocal candidate: original-variable derivatives and chart/resonance witnesses passed')
