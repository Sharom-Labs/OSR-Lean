#!/usr/bin/env python3
"""Replay the written Part 2 rule and its released terminals, locally.

Examples: Nasser M. Abbasi, https://12000.org/. No reference answers are used.
The replay is a subset of Rubi, not an execution of the Wolfram dispatcher.
"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
from fractions import Fraction
import json
from pathlib import Path
import re

import mpmath as mp

from check_rubi_extension import ROOT, WrittenRule, read_rules
from rubi_extension_harmonics import ID
from rubi_extension_match import Downvalues, eval_term, freeze
from rubi_restated import term
from rubi_status.rule_lists import parse_full_form


def release_rules(section, numbers):
    """Read literal rules from the pinned release, preserving defaults."""
    def parse(text):
        text = re.sub(r'\b([A-Za-z]\w*)\.(?=[,\]])', r'\1_.', text)
        return parse_full_form(text.replace('x_symbol', 'x').replace('ImaginaryI', 'I'))

    file = Path('data/rubi-release-rules.tsv')
    with (ROOT / file).open() as src:
        found = {int(r['rule']): r for r in csv.DictReader(src, delimiter='\t')
                 if r['section'].split('/')[-1].startswith(section + ' ')}
    for n in numbers:
        r = found[n]
        yield WrittenRule(f'release:{section}#{n}', file, parse(r['pattern']), parse(r['result']),
                          ['And', *parse(r['conditions'])[1:]])


class OpenResidual(ValueError):
    pass


def unresolved(body):
    raise OpenResidual(f'no selected rule for {body}')


def numeric(expr, env, x):
    """Check the domain of every subexpression before using its value."""
    if isinstance(expr, (int, Fraction)):
        return mp.mpf(expr.numerator) / expr.denominator
    if not isinstance(expr, tuple):
        return x if expr == 'x' else env[expr]
    h, *args = expr
    a = [numeric(t, env, x) for t in args]
    if h == 'Hypergeometric2F1':
        n, alpha, gamma, z = a
        if abs(gamma-alpha-1) > mp.eps*16:
            raise OpenResidual('unsupported Gauss parameter relation')
        if abs(mp.im(alpha)) <= mp.eps*16 and abs(mp.re(alpha)-mp.nint(mp.re(alpha))) <= mp.eps*16 and mp.re(alpha) <= 0:
            raise OpenResidual('nonpositive integer Gauss parameter')
        if abs(mp.im(z)) <= mp.eps*16 and mp.re(z) >= 1:
            raise OpenResidual('Gauss argument on [1,+∞)')
        def gauss_param(t, value):
            return (t.numerator, t.denominator) if isinstance(t, (int, Fraction)) else value
        return mp.hyp2f1(*(gauss_param(t, v) for t, v in zip(args[:3], a[:3])), z)
    if h == 'Power':
        if a[1] == -1 and abs(a[0]) <= mp.eps*16:
            raise OpenResidual('vanishing denominator or exponential rate')
        return a[0]**a[1]
    if h == 'Add': return mp.fsum(a)
    if h == 'Multiply': return mp.fprod(a)
    if h in ('Sec', 'Csc', 'Tan'):
        if abs((mp.sin if h == 'Csc' else mp.cos)(a[0])) <= mp.eps*16:
            raise OpenResidual(f'source pole of {h}')
    if h in ('Simplify', 'Simp'): return a[0]
    funcs = {'Log': mp.log, 'Sin': mp.sin, 'Cos': mp.cos, 'Sec': mp.sec, 'Csc': mp.csc, 'Tan': mp.tan}
    if h not in funcs:
        raise OpenResidual(f'unsupported terminal head {h}')
    return funcs[h](*a)


def witness(source, result):
    """The derivatives are numerical checks, not proofs of nonresonance."""
    points = 0
    for params in (('0.83', '1.30', '0.28', '0.69'), ('0.37', '0.91', '0.42', '0.56')):
        exact = dict(zip('abcd', map(Fraction, params)))
        density, primitive = (eval_term(t, exact) for t in (source, result))
        for x in (mp.mpf('-0.21'), mp.mpf('0.37'), mp.mpc('0.32', '0.24')):
            def f(y):
                return numeric(primitive, {'E': +mp.e, 'I': mp.j, 'Pi': +mp.pi}, y)
            want = numeric(density, {'E': +mp.e, 'I': mp.j, 'Pi': +mp.pi}, x)
            f(x)
            step = mp.mpf('1e-26')
            got = (f(x+step)-f(x-step))/(2*step)
            if abs(got-want) > mp.mpf('1e-45')*max(1, abs(want)):
                raise OpenResidual(f'derivative mismatch at {x}: {mp.nstr(got-want)}')
            points += 1
    return points


def run_case(integrand, rules):
    source = eval_term(freeze(term(integrand)), {})
    trace = Counter()
    result = Downvalues(rules, trace).solve(source, unresolved)
    return trace, result, witness(source, result)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('corpus', type=Path)
    ap.add_argument('--id', type=int, required=True, help='one work case')
    args = ap.parse_args()
    row, = (r for r in json.loads(args.corpus.read_text()) if int(r['id']) == args.id)
    rules = [*release_rules('4.7.7', (24,)), *(r for r in read_rules() if r.id == ID)]
    with mp.workdps(85):
        trace, result, points = run_case(row['integrand'], rules)
    print(json.dumps(dict(id=args.id, trace=trace, points=points, result=result), indent=2,
                     default=str))


if __name__ == '__main__':
    main()
