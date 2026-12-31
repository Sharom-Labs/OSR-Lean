#!/usr/bin/env python3
"""Read the reserved inputs once and test applicable closed chart formulas.

No reference antiderivative is used. This screens local witnesses, not all
parameter specializations or the entire release's dispatch.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path

import check_formulas as formula
from check_selectors import load_rules, parse, screen
from check_released_overlaps import linearity_children, linearity_descendants
from check_released_overlaps import selector
from rubi_extension_match import match


D = formula.D
PARAMETERS = {
    'a': '1.7', 'b': '.31', 'c': '1.9', 'd': '.27', 'e': '1.17',
    'm': '.28', 'n': '1.3', 'p': '.37', 'q': '.71',
}
TERMINALS = {'InnerPower', 'PositiveLattice', 'SignedConicAppell',
             'ReciprocalSquareSplit', 'LinearReciprocal', 'DirectPole', 'ReciprocalPole'}


def number(tree):
    if isinstance(tree, (int, Fraction)):
        v = Fraction(tree)
        return D(v.numerator) / v.denominator
    if tree == 'I':
        return formula.J
    if isinstance(tree, str):
        return D(PARAMETERS.get(tree, '1.43'))
    head, *args = tree
    vals = tuple(map(number, args))
    if head == 'Add':
        return sum(vals)
    if head == 'Multiply':
        return formula.mp.fprod(vals)
    if head == 'Power':
        return formula.power(*vals)
    raise ValueError(f'unsupported constant head {head}')


def probe(route, environment, use_complex):
    def param(key, default=1):
        return number(environment.get(key, default))

    a, b, c, d = map(param, 'abcd')
    p, m, n, q, e = map(param, 'pmnqe')
    if not use_complex:
        assert not any(formula.mp.im(z) for z in (a, b, c, d, p, m, n, q, e))
    points = [D('.62'), D('.94')]
    if use_complex:
        points = [points[0]+formula.J/9, points[1]-formula.J/12]
    if route in ('DirectPole', 'ReciprocalPole'):
        h, ell = -param('g'), -int(param('j'))
        letter = 'direct' if route == 'DirectPole' else 'reciprocal'
        for x in points:
            formula.check(route, lambda z: formula.pole(z, p, h, ell, letter),
                          lambda z: formula.power(z, p)/(z-h)**ell, x, use_complex)
    elif route == 'LinearReciprocal':
        assert c and (a*c+b) and not formula.mp.isint(m)
        formula.linear(m, p, points, use_complex, (a, b, c, d))
    elif route == 'SignedConicAppell':
        assert formula.mp.isint(m/2) and b and a
        if not use_complex:
            assert a >= 0
        formula.quadratic(int(m), p, a, b, c, d, points, use_complex)
    else:
        if route == 'ReciprocalSquareSplit':
            tag, k, q = 'S2', 0, D(-2)
        else:
            tag = 'S1' if route == 'InnerPower' else 'S+'
            k = int(formula.mp.nint((m+1)/n))
            assert abs(m+1-k*n) < D('1e-38')
        formula.aligned(tag, k, n, q, p, points, use_complex, e=e, c=c, a=a, b=b, d=d)


def closed_charts(body, rules, domain):
    for name, _, pattern, guard in rules:
        if name not in TERMINALS:
            continue
        for env in match(pattern, body, {'x': 'x'}):
            try:
                if selector(guard, env) is not True:
                    continue
                probe(name, env, domain == 'complex')
            except formula.DerivativeMismatch:
                raise
            except (AssertionError, ArithmeticError, TypeError, ValueError):
                continue
            return [name]
    children = linearity_children(body)
    results = [closed_charts(child, rules, domain) for child in children]
    if children and all(results):
        return [name for result in results for name in result]
    return []


def check_input(body, rules):
    hits = [screen(expr, rules) for expr in (body, *linearity_descendants(body))]
    applicable = {name for row in hits for name, yes in row.items() if yes is True}
    undecided = {name for row in hits for name, yes in row.items() if yes is None} - applicable
    successes = {domain: charts for domain in ('real', 'complex')
                 if (charts := closed_charts(body, rules, domain))}
    return applicable, undecided, successes


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('corpus', type=Path)
    arg.add_argument('--after', type=int, help='resume after the last fully reported ID')
    args = arg.parse_args()
    source = args.corpus
    if source.name != 'kept-aside.json':
        arg.error('supply only the held-aside input file')
    rows = json.loads(source.read_text())
    assert len(rows) == len({row['id'] for row in rows})
    if args.after is not None:
        ids = [row['id'] for row in rows]
        if args.after not in ids:
            arg.error('resume ID not in the input file')
        rows = rows[ids.index(args.after)+1:]
    # Pole sums can lose digits to cancellation before the stencil divides
    # by the step. Leave working precision for both effects.
    formula.mp.mp.dps = 70
    formula.STEP = D('1e-17')
    rules = load_rules()
    for row in rows:
        body = parse(row['integrand'])
        hits, unknown, successes = check_input(body, rules)
        print(row['id'], 'closed charts', successes, 'selectors', sorted(hits), 'undecided', sorted(unknown))
        if not successes:
            print('  ', row['integrand'])
    print(f'{len(rows)} inputs; {sum(formula.checks.values())} derivative comparisons')


if __name__ == '__main__':
    main()
