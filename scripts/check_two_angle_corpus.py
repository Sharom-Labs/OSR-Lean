#!/usr/bin/env python3
"""Differentiate the proved A0–A5 construction on a local Abbasi corpus.

Input: Nasser M. Abbasi's examples, https://12000.org/. Stored answers are
used only for the size comparison. Run with Python and mpmath installed.
This is not a Mathematica or Rubi pattern-engine run.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
import json
from math import comb
from pathlib import Path
import re

import mpmath as mp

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


def chain(a, c, p, q, k, S, C):
    """Collect A3 residuals, A4 expansions, then terminal expressions by angle."""
    raw = Counter()

    def expand(u, v, pp, qq, coef):
        d = u-v
        sd, cd = S(d), C(d)
        for i in range(pp[0]+1):
            for j in range(pp[1]+1):
                f = comb(pp[0], i)*comb(pp[1], j)*sd**i*cd**(pp[0]-i+j)*(-k*sd)**(pp[1]-j)
                raw[v, qq[0]+pp[0]-i+pp[1]-j, qq[1]+i+j] += coef*f

    def one(u, v, pp, qq, coef):
        if min(pp) >= 0:
            expand(u, v, pp, qq, coef)
        else:
            assert min(qq) >= 0
            expand(v, u, qq, pp, coef)

    residuals = 0
    if min(p) >= 0 or min(q) >= 0:
        one(a, c, p, q, 1)
    else:
        f, g = p.index(min(p)), q.index(min(q))
        r, s = -p[f], -q[g]
        D = (S if f == g else C)(a-c)
        if abs(D) < mp.eps * 8:
            scale = C(a-c) if f == g else S(a-c) * (-k if f else 1)
            pp, qq = list(p), list(q)
            pp[f], qq[g] = 0, -(r+s)
            one(a, c, pp, qq, scale**(-r))
        else:
            l, h = {(0, 0): (1, -1), (1, 1): (-1, 1), (0, 1): (k, 1), (1, 0): (1, k)}[f, g]
            N = r+s-1
            residuals = N+1
            for i in range(N+1):
                pp, qq = list(p), list(q)
                pp[f], pp[1-f] = i-r, pp[1-f]+N-i
                qq[g], qq[1-g] = N-i-s, qq[1-g]+i
                one(a, c, pp, qq, comb(N, i)*(l/D)**i*(h/D)**(N-i))
    out = Counter()
    for (v, m, n), coef in raw.items():
        for j, ratio in recurrence(k, m, n).items():
            out[v, *j] += coef*scalar(ratio)
    return {j: v for j, v in out.items() if abs(v) > mp.eps*64}, residuals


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


class UndefinedSource(ValueError):
    pass


def check_point(source, factors, orientation, v, x):
    hyper = factors[0][0] in HYP
    k, S, C = (-1, mp.sinh, mp.cosh) if hyper else (1, mp.sin, mp.cos)
    v = {**v, 'Pi': mp.pi, **heads(S, C, hyper)}
    try:
        src = arithmetic(source, {**v, 'x': x})  # before canceling poles
    except ZeroDivisionError as err:
        raise UndefinedSource from err
    angles = [tuple(scalar(arithmetic(t, {**v, 'x': j})) for j in (0, 1)) for _, t, _ in factors]
    a, c = angles[0][0], angles[1][0]
    b = angles[0][1]-a
    powers = [tuple(order*i for i in HEADS[HYP.get(name, name)]) for name, _, order in factors]
    sign = 1
    if orientation == 'opposite':
        c, sign = -c, (-1)**(powers[1][0] % 2)
    if not b:
        return mp.diff(lambda y: src*y, x), src, {}, 0
    terms, residuals = chain(a, c, *powers, k, S, C)
    def value(y):
        return sign/b*mp.fsum(weight*primitive(v0+b*y, v0+b*x, tag, m, n, k, S, C)
                             for (v0, tag, m, n), weight in terms.items())
    return mp.diff(value, x, method='step', addprec=45), src, terms, residuals


def size(s):
    """Lexical tokens, including operators and delimiters, ignoring spaces."""
    return len(re.findall(r'[A-Za-z][A-Za-z0-9]*|\d+(?:\.\d+)?|[^\s]', s))


def render(terms, circular):
    # Normalized, collected answer at a numeric parameter specialization.
    # `u` and `v` stand for the two affine angles, including reflection.
    names = dict(zip(sorted({key[0] for key in terms}, key=str), ('u', 'v')))
    s, c = ('Sin', 'Cos') if circular else ('Sinh', 'Cosh')
    result = []
    for (a, tag, m, n), value in terms.items():
        z = names[a]
        S, C = f'{s}[{z}]', f'{c}[{z}]'
        if tag == 'M':
            term = '*'.join(head if e == 1 else f'{head}^{e}' for head, e in ((S,m),(C,n)) if e) or '1'
        else:
            term = {(-1,-1): f'Log[{S}/{C}]', (-1,0): f'Log[{S}/(1+{C})]', (-1,1): f'Log[{S}]',
                    (0,-1): f'Log[(1+{S})/{C}]' if circular else f'ArcTan[{S}]', (0,0): z,
                    (0,1): S, (1,-1): f'Log[{C}]', (1,0): C, (1,1): f'{S}^2/2'}[m,n]
        result.append(f'{mp.nstr(value, 18)}*{term}')
    return 'K*(' + '+'.join(result) + ')'


def run(path):
    rows = json.loads(path.read_text())
    counts = Counter()
    largest = None
    max_residuals = 0
    failures = []
    numbers = ('0.83', '1.30', '0.28', '0.69')
    for row in rows:
        source = parse(row['integrand'])
        orientation, factors = classify(source)
        counts[orientation] += 1
        if factors is None:
            continue
        status = 'pass'
        point_count = 0
        for phases in (numbers, ('0.37', '0.91', '0.37', '0.56')):
            v = dict(zip('abcd', map(mp.mpf, phases)))
            for point in (mp.mpf('-0.21'), mp.mpf('0.37'), mp.mpc('0.32', '0.24')):
                try:
                    derivative, expected, terms, remaining = check_point(source, factors, orientation, v, point)
                except UndefinedSource:
                    counts['source points excluded'] += 1
                    continue
                except (ArithmeticError, ValueError, KeyError) as err:
                    status = 'undefined chain'
                    failures.append((row['id'], str(err)))
                    break
                if abs(derivative-expected) > mp.mpf('1e-45')*max(1, abs(expected)):
                    status = 'mismatch'
                    failures.append((row['id'], str(point), mp.nstr(derivative-expected)))
                    break
                point_count += 1
                max_residuals = max(max_residuals, remaining)
                answer_size = size(render(terms, factors[0][0] not in HYP))
                if largest is None or answer_size > largest['tokens']:
                    largest = dict(id=row['id'], tokens=answer_size, terms=len(terms),
                                   reference_tokens=size(row['answer']), split_residuals=remaining)
            if status != 'pass':
                break
        if point_count < 3 and status == 'pass':
            status = 'insufficient regular source samples'
            failures.append((row['id'], status))
        counts[status] += 1
        counts['points checked'] += point_count
    return dict(corpus=path.name, total=len(rows), counts=counts, max_split_residuals=max_residuals,
                largest=largest, general_half_angle_fallback=0, failures=failures)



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
