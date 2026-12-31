#!/usr/bin/env python3
"""Check coincident-factor bindings, guard witnesses, and derived primitives."""
import mpmath as mp
import sympy as sp

from check_formulas import check
from check_rubi_agreement import rubi, term, written_rules

x = sp.Symbol('x')
rules = {name: rubi(src) for name, src in written_rules() if name.startswith('Collect')}


def guard(cond, env):
    op, *args = cond
    if op == 'or':
        return guard(args[0], env) or guard(args[1], env)
    if op == 'int':
        return sp.sympify(term(args[0], env)).is_integer
    a, b = (term(c, env) for c in args)
    if op == 'eq':
        return a == b
    if op == 'ne':
        return a != b
    if op == 'gt':
        return sp.sympify(a-b).is_positive
    raise ValueError(cond)


# Work 12353: the two proportional half-orders sum to -2. For work
# 12516 the simple pole is proportional to the first radical instead.
half = sp.S.Half
for name, env, expected in (
    ('CollectUnweightedBinomialPole', dict(a=3, b=6, c=2, d=4, e=1, f=-1,
                                         p=-3*half, q=-half, r=-half),
     (2+4*x*x)**-2 * (1-x*x)**-half),
    ('CollectWeightedBinomialPole', dict(a=2, b=-2, c=1, d=-1, e=1, f=2,
                                       g=1, m=2, p=-1, q=half, r=half),
     x*x * (1-x*x)**-half * (1+2*x*x)**half),
):
    rule = rules[name]
    env['x'] = x
    assert all(guard(c, env) for c in rule['conditions'])
    (i, body), = rule['integrals']
    residual = term(body, env)
    assert residual == expected
    assert sp.simplify(term(rule['result'], env | {i: residual})-term(rule['body'], env)) == 0

# The integral-order alternative permits a negative proportionality factor.
for name, rule in rules.items():
    env = dict(a=-2, b=-2, c=1, d=1, e=1, f=2, p=-1, q=-half, r=-half, g=1, m=2, x=x)
    assert all(guard(c, env) for c in rule['conditions'])
    (i, child), = rule['integrals']
    assert sp.simplify(term(rule['result'], env | {i: term(child, env)})-term(rule['body'], env)) == 0

# The normalization keeps a genuinely scaled symbolic weight untouched.
rule = rules['CollectWeightedBinomialPole']
m = sp.Symbol('m')
env = dict(a=2, b=2, c=1, d=1, e=3, f=1, p=-2, q=-1, r=-1, g=2, m=m, x=x)
assert all(guard(c, env) for c in rule['conditions'])
(i, child), = rule['integrals']
assert sp.cancel(term(rule['result'], env | {i: term(child, env)})-term(rule['body'], env)) == 0

# Dropping the positive-scale or integer-order test can reverse the
# square root even with all three bases strictly off the principal cut.
k, v = mp.mpc(-1, 1), mp.j
assert abs(mp.sqrt(k*v)+mp.sqrt(k)*mp.sqrt(v)) < mp.mpf('1e-45')
assert abs(mp.sqrt(k*v)-mp.sqrt(k)*mp.sqrt(v)) > 2
# Zero retained slope with determinant zero need not be singular in the source.
rule = rules['CollectUnweightedBinomialPole']
env = dict(a=2, b=0, c=3, d=0, e=1, f=2, p=-1, q=-half, r=-half, x=1)
assert not guard(rule['conditions'][0], env)
assert guard(rule['conditions'][1], env) and guard(rule['conditions'][2], env)
assert term(rule['body'], env) > 0
# A nonzero determinant makes the factor ratio wrong at a regular point.
env = dict(a=2, b=1, c=1, d=1, e=1, f=2, p=-1, q=-half, r=-half, x=1)
assert not guard(rule['conditions'][2], env)
(i, child), = rule['integrals']
assert term(rule['result'], env | {i: term(child, env)}) != term(rule['body'], env)


def unweighted(t):
    y = t/mp.sqrt(1-t*t)
    res = y/(3*(1+3*y*y))+2*mp.atan(mp.sqrt(3)*y)/(3*mp.sqrt(3))
    return (mp.mpf(3)/2)**(-mp.mpf(3)/2)*res/4


def weighted(t):
    Y = mp.sqrt(1-t*t)*mp.sqrt(1+2*t*t)
    phi = mp.asin(t)
    F, E = mp.ellipf(phi, -2), mp.ellipe(phi, -2)
    K2 = (E-F)/2
    K4 = (F+2*K2-t*Y)/6
    return (K2+2*K4)/2


points = [mp.mpf('-0.4'), 0, mp.mpf('0.3'), mp.mpc('0.2', '0.25')]
check('work 12353 proportional half-orders', unweighted,
      lambda t: 1/((3+6*t*t)**mp.mpf('1.5')*mp.sqrt(2+4*t*t)*mp.sqrt(1-t*t)), points)
check('work 12516 proportional integral pole', weighted,
      lambda t: t*t*mp.sqrt(1-t*t)*mp.sqrt(1+2*t*t)/(2-2*t*t), points)
print('Proportional binomials: two literal specializations and eight derivative checks passed')
