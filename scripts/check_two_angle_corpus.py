#!/usr/bin/env python3
"""Replay literal two-angle Rubi downvalues on a local Abbasi corpus.

Use Python with mpmath, and examples from https://12000.org/ (Nasser M. Abbasi).
The only modelled pattern/evaluation constructs are those these rules use. This
is not a full Rubi dispatcher; residual one-angle primitives are checked locally.
"""
from __future__ import annotations

import argparse
import ast
import csv
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
import json
from pathlib import Path
import re

import mpmath as mp

from check_rubi_extension import ROOT, WrittenRule, read_rules
from rubi_extension_match import (Downvalues, at, eval_term, free_of, freeze, integer, match,
                                  mul, add, power)
from rubi_restated import term
from rubi_status.rule_lists import parse_full_form

HEADS = dict(zip(('Sin', 'Cos', 'Tan', 'Cot', 'Sec', 'Csc'),
                 ((1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0))))
HYP = dict(zip(('Sinh', 'Cosh', 'Tanh', 'Coth', 'Sech', 'Csch'), HEADS))


def parse(s):
    return ast.parse(s.replace('[', '(').replace(']', ')').replace('^', '**').strip(), mode='eval').body


def arithmetic(node, variables):
    match node:
        case ast.Constant(value=v) if isinstance(v, int):
            return Fraction(v)
        case ast.Name(id=k):
            return variables[k]
        case ast.UnaryOp(op=ast.USub(), operand=a):
            return -arithmetic(a, variables)
        case ast.BinOp(left=a, op=op, right=b):
            left, right = arithmetic(a, variables), arithmetic(b, variables)
            if not (isinstance(left, Fraction) and isinstance(right, Fraction)):
                left, right = scalar(left), scalar(right)
            match op:
                case ast.Add(): return left + right
                case ast.Sub(): return left - right
                case ast.Mult(): return left * right
                case ast.Div(): return left / right
                case ast.Pow(): return left ** int(right)
        case ast.Call(func=ast.Name(id=k), args=[a]):
            return variables[k](scalar(arithmetic(a, variables)))
    raise ValueError(ast.dump(node))


def raw_factors(n, e=1):
    match n:
        case ast.BinOp(left=a, op=ast.Mult(), right=b):
            return raw_factors(a, e) + raw_factors(b, e)
        case ast.BinOp(left=a, op=ast.Div(), right=b):
            return raw_factors(a, e) + raw_factors(b, -e)
        case ast.BinOp(left=a, op=ast.Pow(), right=b):
            v = arithmetic(b, {})
            if v.denominator != 1:
                raise ValueError('noninteger order')
            return raw_factors(a, e * int(v))
        case ast.Call(func=ast.Name(id=k), args=[a]) if k in HEADS or k in HYP:
            return [(k, a, e)]
    raise ValueError('not a product of angular powers')


def polynomial(n):
    match n:
        case ast.Constant(value=v) if isinstance(v, int): return {(): Fraction(v)}
        case ast.Name(id=v): return {(v,): Fraction(1)}
        case ast.UnaryOp(op=ast.USub(), operand=a): return {k: -v for k, v in polynomial(a).items()}
        case ast.BinOp(left=a, op=op, right=b):
            l, r = polynomial(a), polynomial(b)
            if isinstance(op, (ast.Add, ast.Sub)):
                for k, v in r.items():
                    l[k] = l.get(k, 0) + (-v if isinstance(op, ast.Sub) else v)
                return {k: v for k, v in l.items() if v}
            if isinstance(op, ast.Div) and r.keys() == {()}:
                return {k: v / r[()] for k, v in l.items()}
            if isinstance(op, ast.Mult):
                out = defaultdict(Fraction)
                for k, v in l.items():
                    for j, w in r.items():
                        out[tuple(sorted(k+j))] += v*w
                return {k: v for k, v in out.items() if v}
    raise ValueError('not an affine angle')


def slope(n):
    p = polynomial(n)
    if any(m.count('x') > 1 for m in p):
        raise ValueError('nonlinear angle')
    return {tuple(v for v in m if v != 'x'): c for m, c in p.items() if 'x' in m}


def classify(n):
    try:
        f, g = raw_factors(n)
        b, d = slope(f[1]), slope(g[1])
        if (f[0] in HYP) != (g[0] in HYP):
            return 'mixed families', None
    except (ValueError, KeyError):
        return 'not Part 1 product', None
    if b == d:
        return 'equal', (f, g)
    if b == {v: -c for v, c in d.items()}:
        return 'opposite', (f, g)
    return 'different', None


def heads(S, C, hyper):
    names = list(HYP if hyper else HEADS)
    return dict(zip(names, (S, C, lambda z: S(z)/C(z), lambda z: C(z)/S(z),
                            lambda z: 1/C(z), lambda z: 1/S(z))))


@cache
def recurrence(k, m, n):
    """Linear combination of monomials and the nine terminal primitives."""
    if m < -1:
        p, q, a, b = m+1, n+1, Fraction(1, m+1), Fraction(k*(m+n+2), m+1)
        child = recurrence(k, m+2, n)
    elif n < -1:
        p, q, a, b = m+1, n+1, Fraction(-1, n+1), Fraction(m+n+2, n+1)
        child = recurrence(k, m, n+2)
    elif m > 1:
        p, q, a, b = m-1, n+1, Fraction(-1, k*(m+n)), Fraction(m-1, k*(m+n))
        child = recurrence(k, m-2, n)
    elif n > 1:
        p, q, a, b = m+1, n-1, Fraction(1, m+n), Fraction(n-1, m+n)
        child = recurrence(k, m, n-2)
    else:
        return {('T', m, n): Fraction(1)}
    out = {j: b*v for j, v in child.items() if b*v}
    key = 'M', p, q
    out[key] = out.get(key, 0) + a
    return {j: v for j, v in out.items() if v}


def scalar(q):
    return mp.mpf(q.numerator) / q.denominator if isinstance(q, Fraction) else q


def primitive(z, z0, tag, m, n, k, S, C):
    s, c, s0, c0 = S(z), C(z), S(z0), C(z0)
    if tag == 'M': return s**m*c**n
    def log_ratio(f, f0): return mp.log(f/f0)
    match m, n:
        case -1, -1: return log_ratio(s/c, s0/c0)
        case -1, 0:
            sign = 1 if abs(1+c0) >= abs(1-c0) else -1
            return sign*log_ratio(s/(1+sign*c), s0/(1+sign*c0))
        case -1, 1: return log_ratio(s, s0)
        case 0, -1:
            if k == -1 and not isinstance(z0, mp.mpc): return mp.atan(s)
            l = 1 if k == 1 else mp.j
            return log_ratio((1+l*s)/c, (1+l*s0)/c0)/l
        case 0, 0: return z
        case 0, 1: return s
        case 1, -1: return -log_ratio(c, c0)/k
        case 1, 0: return -c/k
        case 1, 1: return s*s/2
    raise AssertionError((tag, m, n))


def released_product_rule():
    """Read the existing cosine product rule, not a new Part 1 reduction."""
    with (ROOT/'data/rubi-release-rules.tsv').open() as file:
        row, = (r for r in csv.DictReader(file, delimiter='\t')
                if '/4.7.9 ' in r['section'] and r['rule'] == '56')
    src = re.sub(r'\b([A-Za-z]\w*)\.(?=[,\]])', r'\1_.', row['pattern'])
    lhs = parse_full_form(src.replace('x_symbol', 'x'))
    rhs = parse_full_form(row['result'])
    guards = parse_full_form(row['conditions'])
    return WrittenRule('release:4.7.9#56', Path('data/rubi-release-rules.tsv'), lhs, rhs, ['And', *guards[1:]])


AFFINE = freeze(term('a_.+b_.*x_'))


def terminal(body):
    """Collect a residual only if it belongs to the released one-angle family.

    The local A5 primitive evaluator below is separate from rule selection.
    It is not permission to normalize or expand another two-angle product.
    """
    items = body[1:] if at(body, 'Multiply') else (body,)
    constants, orders = [], Counter()
    angle = family = None
    for t in items:
        if free_of(t, 'x'):
            constants.append(t)
            continue
        f, n = t[1:] if at(t, 'Power') else (t, 1)
        if not isinstance(f, tuple) or len(f) != 2 or f[0] not in ('Sin', 'Cos', 'Sinh', 'Cosh') or not integer(n):
            raise ValueError(f'no elementary one-angle residual: {body}')
        if angle is None:
            angle, family = f[1], f[0].endswith('h')
        if angle != f[1] or family != f[0].endswith('h'):
            raise ValueError(f'unreduced two-angle residual: {body}')
        orders[f[0][:3]] += int(n)
    if angle is None:
        return mul(*constants, ('Primitive', 0, 1, 'T', 0, 0, 1))
    env = next((e for e in match(AFFINE, angle, {'x': 'x'})
                if free_of(e['a'], 'x') and free_of(e['b'], 'x')), None)
    if env is None:
        raise ValueError(f'nonaffine residual: {angle}')
    a, b = env['a'], env['b']
    k = -1 if family else 1
    out = [mul(coef, ('Primitive', a, b, tag, m, n, k))
           for (tag, m, n), coef in recurrence(k, orders['Sin'], orders['Cos']).items()]
    return mul(*constants, power(b, -1), add(*out))


def value(t, env, x, origin=None):
    if isinstance(t, (int, Fraction)):
        return scalar(t)
    if t == 'x':
        return x
    if not isinstance(t, tuple):
        return env[t]
    h, *args = t
    if h == 'Primitive':
        a, b, tag, m, n, k = args
        a, b = value(a, env, x), value(b, env, x)
        S, C = (mp.sin, mp.cos) if k == 1 else (mp.sinh, mp.cosh)
        return primitive(a+b*x, a+b*origin, tag, m, n, k, S, C)
    args = [value(s, env, x, origin) for s in args]
    if h == 'Add': return mp.fsum(args)
    if h == 'Multiply': return mp.fprod(args)
    if h == 'Power': return args[0] ** int(args[1])
    return env[h](*args)


def run(path):
    rows = json.loads(path.read_text())
    rules = [r for r in read_rules() if r.path.name in ('4.7.m', '6.7.m')]
    rules.append(released_product_rule())
    counts, symbolic_trace = Counter(), Counter()
    failures = []
    for row in rows:
        source = parse(row['integrand'])
        orientation, factors = classify(source)  # counts only; no matcher inputs from here
        counts[orientation] += 1
        if factors is None:
            continue
        expr = freeze(term(row['integrand']))
        env = {'Pi': mp.pi, **heads(mp.sin, mp.cos, False), **heads(mp.sinh, mp.cosh, True)}
        try:
            downvalues = Downvalues(rules, symbolic_trace)
            downvalues.solve(eval_term(expr, {}), terminal)
            for params in (('0.83', '1.30', '0.28', '0.69'), ('0.37', '0.91', '0.42', '0.56')):
                exact = dict(zip('abcd', map(Fraction, params)))
                result = Downvalues(rules, Counter()).solve(eval_term(expr, exact), terminal)
                for point in (mp.mpf('-0.21'), mp.mpf('0.37'), mp.mpc('0.32', '0.24')):
                    numeric = {**env, **exact}
                    expected = arithmetic(source, {**numeric, 'x': point})
                    actual = mp.diff(lambda x: value(result, env, x, point), point, method='step', addprec=45)
                    if abs(actual-expected) > mp.mpf('1e-45')*max(1, abs(expected)):
                        raise ValueError(f'derivative mismatch at {point}: {mp.nstr(actual-expected)}')
                    counts['points checked'] += 1
        except (ArithmeticError, KeyError, ValueError) as ex:
            failures.append((row['id'], str(ex)))
        else:
            counts['pass'] += 1
    return dict(corpus=path.name, total=len(rows), counts=counts, symbolic_trace=symbolic_trace,
                general_half_angle_fallback=0, failures=failures)


# Release locators for the adjacent specific patterns, not guessed winners
# across Mathematica's entire DownValues dispatch.
FIRST_MULTIPLIERS = {
    ('Sin', 'Tan'): 62, ('Cos', 'Cot'): 63,
    ('Sin', 'Cot'): 64, ('Cos', 'Tan'): 65,
    ('Sin', 'Sec'): 66, ('Cos', 'Csc'): 67,
    ('Sin', 'Csc'): 68, ('Cos', 'Sec'): 69,
}
HYP_TO_CIRC = {**HYP, 'Tanh': 'Tan', 'Coth': 'Cot', 'Sech': 'Sec', 'Csch': 'Csc'}


def adjacent_patterns(factors, orientation):
    if factors is None:
        return []
    hyper = factors[0][0] in HYP
    section = '6.7.9' if hyper else '4.7.9'
    h, j = [(HYP_TO_CIRC.get(k, k), n) for k, _, n in factors]
    out = []
    for (u, m), (v, n) in ((h,j),(j,h)):
        if m == 1 and n > 0 and orientation == 'equal' and (u,v) in FIRST_MULTIPLIERS:
            out.append(FIRST_MULTIPLIERS[u,v] + (2 if hyper else 0))
    if h[1] > 0 and j[1] > 0 and h[0] == j[0] and h[0] in ('Sin', 'Cos'):
        out.append((86 if hyper else 94) + (h[0] == 'Cos'))
    if not hyper and h[1] > 0 and j[1] > 0 and {h[0],j[0]} == {'Sin','Cos'}:
        out.append(60)
    if h == j and h[1] == 1 and h[0] in ('Sec', 'Csc', 'Tan', 'Cot'):
        out.append((88 if hyper else 96) + ('Sec', 'Csc', 'Tan', 'Cot').index(h[0]))
    return [f'{section}#{i}' for i in sorted(set(out))]


def precedence(path):
    """Report an ordering argument, not a match-engine test or a new oracle."""
    print('id\tpart1_shape\tadjacent_release_candidates\texisting_rule_still_first')
    for row in json.loads(path.read_text()):
        shape, factors = classify(parse(row['integrand']))
        candidates = ','.join(adjacent_patterns(factors, shape)) or '-'
        print(f"{row['id']}\t{shape}\t{candidates}\tyes (release-first placement)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('--precedence', action='store_true', help='record release-first placement arguments')
    args = parser.parse_args()
    if args.precedence:
        precedence(args.corpus)
        return 0
    mp.mp.dps = 85
    report = run(args.corpus)
    print(json.dumps(report, indent=2))
    return int(bool(report['failures']))


if __name__ == '__main__':
    raise SystemExit(main())
