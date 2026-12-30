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
from functools import cache
import json
from pathlib import Path
import re

import mpmath as mp

from check_rubi_extension import ROOT, WrittenRule, read_rules
from rubi_extension_harmonics import ID
from rubi_extension_reciprocal import ID as RECIPROCAL_ID
from rubi_extension_match import eval_term, freeze
from check_two_angle_corpus import classify, parse
from rubi_restated import term
from rubi_status.rule_lists import parse_full_form
from rubi_harmonic_release import ReleaseReplay, OpenResidual


RELEASE_TABLE = Path('data/rubi-release-rules.tsv')


@cache
def release_table():
    with (ROOT / RELEASE_TABLE).open() as src:
        return {(r['section'].split('/')[-1].split()[0], int(r['rule'])): r
                for r in csv.DictReader(src, delimiter='\t')}


def release_rules(section, numbers):
    """Read literal rules from the pinned release, preserving defaults."""
    def parse(text):
        text = re.sub(r'\b([A-Za-z]\w*)\.(?=[,\]])', r'\1_.', text)
        return parse_full_form(text.replace('x_symbol', 'x').replace('ImaginaryI', 'I'))

    for n in numbers:
        r = release_table()[section, n]
        yield WrittenRule(f'release:{section}#{n}', RELEASE_TABLE, parse(r['pattern']), parse(r['result']),
                          ['And', *parse(r['conditions'])[1:]])


def unresolved(body):
    raise OpenResidual(f'no selected rule for {body}')


def nonpositive_integer(z):
    return near_zero(mp.im(z)) and near_zero(mp.re(z)-mp.nint(mp.re(z))) and mp.re(z) <= 0


def near_zero(z):
    return abs(z) <= mp.eps*16


def gauss_cut(z):
    return near_zero(mp.im(z)) and mp.re(z) >= 1


def gauss_head(expr):
    if isinstance(expr, tuple):
        if expr[0] == 'Hypergeometric2F1':
            yield expr
        else:
            for a in expr[1:]:
                yield from gauss_head(a)


def select_charts(expr, env, x, trace):
    """Choose at the centre, then keep that local formula throughout differentiation."""
    if not isinstance(expr, tuple):
        return expr
    h, *args = expr
    if h == 'GaussChartChoice':
        direct, reciprocal = args
        _, _, q, _, z = next(gauss_head(direct))
        if not nonpositive_integer(numeric(q, env, x)) and gauss_cut(numeric(z, env, x)):
            trace[RECIPROCAL_ID] += 1
            return reciprocal
        return direct
    return (h, *(select_charts(a, env, x, trace) for a in args))


def numeric(expr, env, x):
    """Check the domain of every subexpression before using its value."""
    if isinstance(expr, (int, Fraction)):
        return mp.mpf(expr.numerator) / expr.denominator
    if not isinstance(expr, tuple):
        return x if expr == 'x' else env[expr]
    h, *args = expr
    if h == 'ConditionalExpression':
        body, condition = args
        if not numeric(condition, env, x):
            raise OpenResidual('reciprocal chart domain is not satisfied')
        return numeric(body, env, x)
    if h == 'Element' and args[1] == 'Integers':
        z = numeric(args[0], env, x)
        return near_zero(mp.im(z)) and near_zero(mp.re(z)-mp.nint(mp.re(z)))
    a = [numeric(t, env, x) for t in args]
    if h == 'And': return all(a)
    if h == 'Or': return any(a)
    if h == 'Not': return not a[0]
    if h == 'Less': return a[0] < a[1]
    if h == 'LessEqual': return near_zero(mp.im(a[0])) and mp.re(a[0]) <= a[1]
    if h == 'Unequal': return not near_zero(a[0]-a[1])
    if h == 'Arg': return mp.arg(a[0])
    if h == 'Abs': return abs(a[0])
    if h == 'Hypergeometric2F1':
        n, alpha, gamma, z = a
        if abs(gamma-alpha-1) > mp.eps*16:
            raise OpenResidual('unsupported Gauss parameter relation')
        if nonpositive_integer(alpha):
            raise OpenResidual('nonpositive integer Gauss parameter')
        if gauss_cut(z):
            raise OpenResidual('Gauss argument on [1,+∞)')
        def gauss_param(t, value):
            return (t.numerator, t.denominator) if isinstance(t, (int, Fraction)) else value
        # Integer first parameter: use the contiguous recurrence from the
        # n=1 Gauss value. This avoids the unstable generic continuation at
        # c-a-b=1-n; it evaluates the head, not an extra integration rule.
        if mp.im(n) or mp.re(n) != int(mp.re(n)) or mp.re(n) < 1:
            raise OpenResidual('nonpositive or noninteger first Gauss parameter')
        beta, next_beta = (gauss_param(t, v) for t, v in zip(args[1:3], a[1:3]))
        # Pfaff gives a fast series on the real samples' unit-circle arcs.
        # The sampled complex points are already inside the disk of convergence.
        if abs(z) > mp.mpf('0.8') and abs(z/(z-1)) < mp.mpf('0.8'):
            value = mp.hyp2f1((1, 1), (1, 1), next_beta, z/(z-1), maxterms=2000)/(1-z)
        else:
            value = mp.hyp2f1((1, 1), beta, next_beta, z, maxterms=2000)
        for j in range(1, int(mp.re(n))):
            value = (alpha*(1-z)**(-j) + (j-alpha)*value)/j
        return value
    if h == 'Power':
        if a[1] == -1 and abs(a[0]) <= mp.eps*16:
            raise OpenResidual('vanishing denominator or exponential rate')
        return a[0]**a[1]
    if h == 'Add': return mp.fsum(a)
    if h == 'Multiply': return mp.fprod(a)
    if h in ('Sec', 'Csc', 'Tan', 'Cot'):
        if abs((mp.sin if h in ('Csc', 'Cot') else mp.cos)(a[0])) <= mp.eps*16:
            raise OpenResidual(f'source pole of {h}')
    if h in ('Simplify', 'Simp'): return a[0]
    if h == 'Atanh':
        if abs(mp.im(a[0])) <= mp.eps*16 and abs(mp.re(a[0])) >= 1:
            raise OpenResidual('ArcTanh argument on its cut')
        return mp.atanh(a[0])
    if h == 'Log' and abs(mp.im(a[0])) <= mp.eps*16 and mp.re(a[0]) <= 0:
        raise OpenResidual('Log argument on its cut')
    if h == 'Cot': return mp.cot(a[0])
    funcs = {'Log': mp.log, 'Sin': mp.sin, 'Cos': mp.cos, 'Sec': mp.sec, 'Csc': mp.csc, 'Tan': mp.tan}
    if h not in funcs:
        raise OpenResidual(f'unsupported terminal head {h}')
    return funcs[h](*a)


def check_derivative(source, result, env, x, trace):
    want = numeric(source, env, x)
    primitive = select_charts(result, env, x, trace)
    f = lambda y: numeric(primitive, env, y)
    f(x)
    step = mp.mpf('1e-26')
    got = (f(x+step)-f(x-step))/(2*step)
    if abs(got-want) > mp.mpf('1e-45')*max(1, abs(want)):
        raise OpenResidual(f'derivative mismatch at {x}: {mp.nstr(got-want)}')


def witness(source, result, trace):
    """The derivatives are numerical checks, not proofs of nonresonance."""
    points = 0
    for params in (('0.83', '1.30', '0.28', '0.69'), ('0.37', '0.91', '0.42', '0.56')):
        exact = dict(zip('abcd', map(Fraction, params)))
        density, primitive = (eval_term(t, exact) for t in (source, result))
        for x in (mp.mpf('0.63'), mp.mpf('0.71'), mp.mpc('0.72', '0.9')):
            check_derivative(density, primitive, {'E': +mp.e, 'I': mp.j, 'Pi': +mp.pi}, x, trace)
            points += 1
    return points


def run_case(integrand, rules):
    source = eval_term(freeze(term(integrand)), {})
    trace = Counter()
    result = ReleaseReplay(rules, trace).solve(source, unresolved)
    return trace, result, witness(source, result, trace)


def rules_to_replay():
    # This is the audited subset. Do not replace an unresolved route with an
    # integrator or claim total precedence across all release downvalues.
    groups = (('4.7.9', (43, 46)), ('4.7.7', (11, 12, 15, 16, 17, 18, 21, 22, 23, 24)),
              ('2.3', (1, 58)), ('4.3.1.1', (1, 3)), ('4.5.1.1', (1, 2, 4)),
              ('1.1.1.1', (23, 30)), ('4.1.0.1', (1,)))
    for section, numbers in groups:
        yield from release_rules(section, numbers)
    yield from (r for r in read_rules() if r.id in (ID, RECIPROCAL_ID))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('corpus', type=Path)
    ap.add_argument('--id', type=int, help='one case; otherwise select Part 2 only')
    ap.add_argument('--expect', type=int, help='fail if the selected case count differs')
    args = ap.parse_args()
    rows = json.loads(args.corpus.read_text())
    if args.id is not None:
        rows = [r for r in rows if int(r['id']) == args.id]
        if not rows:
            ap.error(f'no case {args.id}')
    else:
        rows = [r for r in rows if classify(parse(r['integrand']))[0] == 'different']
    if args.expect is not None and len(rows) != args.expect:
        ap.error(f'expected {args.expect} selected cases, got {len(rows)}')
    rules = list(rules_to_replay())
    report = []
    with mp.workdps(85):
        for row in rows:
            entry = {'id': row['id']}
            try:
                trace, result, points = run_case(row['integrand'], rules)
                entry.update(trace=trace, points=points)
                if args.id is not None:
                    entry['result'] = result
            except (ValueError, ArithmeticError, KeyError) as e:
                entry['open'] = str(e)
            report.append(entry)
    print(json.dumps(report, indent=2, default=str))
    return bool(args.id is not None and 'open' in report[0])


if __name__ == '__main__':
    raise SystemExit(main())
