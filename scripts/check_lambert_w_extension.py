#!/usr/bin/env python3
"""Replay the written §8.9 downvalues and test derivatives on local charts.

This bounded interpreter is not a Wolfram kernel. It reads only input
commands from the local corpus, never any stored answer or reference timing.
"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
from dataclasses import dataclass
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import re
import sqlite3

import mpmath as mp

from check_rubi_extension import ROOT, read_rules
from rubi_extension_lambert import FILE, PREFIX
from rubi_extension_match import (Number, add, at, eval_term, expand_linear, free_of,
                                  freeze, integer, match, mul, power)
from rubi_restated import term
from rubi_status.rule_lists import parse_full_form


@dataclass(frozen=True)
class Solved:
    expr: object
    rules: tuple[str, ...]


class OpenCase(ValueError):
    pass


def normalize(t):
    if not isinstance(t, tuple):
        return t
    h, *xs = t
    xs = [normalize(a) for a in xs]
    if h == 'Power':
        base, exponent = xs
        # An outer integer power of a nonzero principal power does not
        # distribute across the base; it only multiplies the exponent.
        if at(base, 'Power') and integer(exponent):
            base, exponent = base[1], mul(base[2], exponent)
        return power(base, expand_linear(exponent))
    if h in ('Add', 'Multiply'):
        return expand_linear((h, *xs)) if all(free_of(a, 'x') for a in xs) else (
            add(*xs) if h == 'Add' else mul(*xs))
    if h == 'Sqrt':
        from fractions import Fraction
        return power(xs[0], Fraction(1, 2))
    if h == 'Exp':
        return power('E', xs[0])
    return (h, *xs)


def part(t, i):
    return t[i]


UTILITIES = {'SameQ': lambda u, v: u == v, 'Part': part,
             'Head': lambda t: t[0] if isinstance(t, tuple) else 'Atom'}


@cache
def proposed():
    return [(r.id, freeze(r.pattern[1]), freeze(r.result), freeze(r.guards))
            for r in read_rules() if r.path.name == FILE]


@cache
def release():
    # Only terminating elementary forms and the checked positive-integer
    # reduction are replayed here, not all release dispatch (e.g. Gamma).
    select = {'8.9': {11, 22, 30, 33, 35, 36}, '1.1.1.1': {15, 16, 30},
              '2.3': {1}, '2.1': {2}}
    found = {}
    with (ROOT / 'data/rubi-release-rules.tsv').open() as file:
        for row in csv.DictReader(file, delimiter='\t'):
            section = row['section'].split('/')[-1].split()[0]
            n = int(row['rule'])
            if n in select.get(section, ()):
                found[section, n] = tuple(freeze(parse_full_form(row[k]))
                                           for k in ('pattern', 'result', 'conditions'))
    assert set(found) == {(s, n) for s in select for n in select[s]}
    return found


def elementary_moment(r, k):
    # Normalize Exp to E^... and bind the release affine/exponential schemas
    # with zero intercepts, unit scales and $UseGamma=False. The recursion is
    # lifted from the actual 2.1 #2 RHS, not a separately coded primitive.
    if r == 0:
        section, number = '1.1.1.1', 15 if k == -1 else 16
        ans = eval_term(release()[section, number][1], {'x': 'x', 'a': 1, 'm': k})
        return Solved(ans, (f'release:{section}#{number}',))
    if not (isinstance(r, Number) and integer(k) and k >= 0):
        return None
    if k == 0:
        ans = eval_term(release()['2.3', 1][1], {'x': 'x', 'F': 'E', 'n': 1,
                        'v': mul(r, 'x'), 'D': lambda _v, _x: r})
        return Solved(ans, ('release:2.3#1',))
    low = elementary_moment(r, k - 1)
    ans = eval_term(release()['2.1', 2][1], dict(x='x', F='E', b=1, c=0, d=1, e=0,
                                              f=1, g=r, n=1, m=k, Int=lambda *_: low.expr))
    return Solved(ans, ('release:2.1#2', *low.rules))


def moment(body):
    body = normalize(body)
    factors = body[1:] if at(body, 'Multiply') else (body,)
    es = [t for t in factors if at(t, 'Power') and t[1] == 'E']
    if len(es) > 1:
        raise OpenCase('not a single exponential moment')
    r = expand_linear(mul(es[0][2], power('x', -1))) if es else 0
    k = {(): 0, ('x',): 1}.get(tuple(t for t in factors if t not in es))
    if k is None:
        left = [t for t in factors if t not in es]
        if len(left) != 1 or not at(left[0], 'Power') or left[0][1] != 'x':
            raise OpenCase('not a power moment')
        k = left[0][2]
    if not free_of(k, 'x') or not free_of(r, 'x'):
        raise OpenCase('nonconstant moment parameter')
    if (result := elementary_moment(r, k)) is not None:
        return result
    # Keep the written power/exponential factors for the residual matcher,
    # including x^0 and r=1 (optional order/rate bindings are supplied below).
    body = ('Multiply', ('Power', 'E', ('Multiply', r, 'x')), ('Power', 'x', k))
    for key, pat, rhs, guards in proposed():
        if not key.endswith(('Moment', 'MomentStep')):
            continue
        for env in match(pat, body, {'x': 'x', 'r': r, 'k': k}):
            if eval_term(guards, env) is not True:
                continue
            used = [key]

            def integrate(f, x):
                if x != 'x':
                    raise OpenCase('unexpected moment binder')
                sub = moment(f)
                used.extend(sub.rules)
                return sub.expr

            return Solved(eval_term(rhs, env | {'Int': integrate}), tuple(used))
    raise OpenCase(f'no written moment rule for order {k!r}')


def select(body, sign, substitutions=None):
    # Only these substitutions may specialize symbolic parameters. The
    # matcher never infers nonresonance from an unknown IntegerQ.
    body = normalize(eval_term(body, substitutions or {}))
    for key, pat, rhs, guards in proposed():
        if not key.endswith('PositiveChart' if sign == 1 else 'NegativeChart'):
            continue
        for env in match(pat, body, {'x': 'x', **UTILITIES}):
            if eval_term(guards, env) is not True:
                continue
            chart = eval_term(rhs, env)
            used = [key]

            def resolve(t):
                if not isinstance(t, tuple):
                    return t
                if at(t, 'Subst'):
                    _, call, x, v = t
                    if not at(call, 'Int') or call[2] != x or x != 'x':
                        raise OpenCase('unexpected pullback residual')
                    res = moment(call[1])
                    used.extend(res.rules)
                    return ('Subst', res.expr, 'x', v)
                return (t[0], *(resolve(u) for u in t[1:]))

            return Solved(resolve(chart), tuple(used))
    raise OpenCase('no monomial ProductLog pattern')


def evaluate(t, env):
    if not isinstance(t, tuple):
        if isinstance(t, Number):
            return mp.mpf(t.numerator) / t.denominator
        return {'E': mp.e, 'Pi': mp.pi, **env}[t]
    h, *xs = t
    if h == 'ConditionalExpression':
        if not evaluate(xs[1], env):
            raise OpenCase('point excluded by a written condition')
        return evaluate(xs[0], env)
    if h == 'Subst':
        return evaluate(xs[0], env | {xs[1]: evaluate(xs[2], env)})
    if h == 'And':
        return all(evaluate(a, env) for a in xs)
    if h == 'Or':
        return any(evaluate(a, env) for a in xs)
    if h == 'Element':
        a = evaluate(xs[0], env)
        return xs[1] == 'Integers' and a.imag == 0 and a.real == mp.floor(a.real)
    a = [evaluate(s, env) for s in xs]
    return dict(Add=lambda *s: mp.fsum(s), Multiply=lambda *s: mp.fprod(s), Power=mp.power,
                ProductLog=mp.lambertw, Log=mp.log, Exp=mp.exp, Arg=mp.arg, Abs=abs,
                Sqrt=mp.sqrt, HypergeometricPFQ=mp.hyper, List=lambda *s: list(s),
                Unequal=lambda x, y: x != y, Less=lambda x, y: x < y,
                LessEqual=lambda x, y: x.real <= y.real, Not=lambda a: not a)[h](*a)


def check_derivative(body, result, env):
    x = env['x']
    want = evaluate(body, env)
    got = mp.diff(lambda t: evaluate(result.expr, env | {'x': t}), x)
    error = abs(got - want) / max(1, abs(want))
    if not mp.isfinite(error) or error > mp.mpf('1e-35'):
        raise AssertionError(f'derivative error {mp.nstr(error)} with {env}: {result.rules}')
    return error


def source_parameters(body, sign):
    for key, pat, _, guards in proposed():
        if key.endswith('PositiveChart' if sign == 1 else 'NegativeChart'):
            for env in match(pat, normalize(body), {'x': 'x', **UTILITIES}):
                if eval_term(guards, env) is True:
                    return env
    raise OpenCase('no monomial ProductLog pattern')


def sample_points(body, sign):
    bindings = source_parameters(body, sign)
    pars = dict(n=3, m=2, p=mp.mpf('0.3'), d=mp.mpf('1.4'))
    n = evaluate(bindings['n'], pars)
    u = bindings['u']
    weight = 0 if u == 1 else 1 if u == 'x' else evaluate(u[2], pars)
    negative_x = n.imag == 0 and n == mp.floor(n.real) and weight.imag == 0 and weight == mp.floor(weight.real)
    # Choose the argument, then freeze a. This tests either source sign without
    # changing parameters during differentiation. c*w is positive at real
    # samples even for genuinely fractional p.
    targets = [(mp.mpf('0.9'), mp.mpf('0.4') if sign == 1 else -mp.mpf('0.16')),
               (mp.mpc('0.8', '0.2'), mp.mpc(sign * mp.mpf('0.18'), '0.11')),
               (mp.mpc('0.9', '-0.1'), -1 / mp.e + mp.mpc('0', '1e-8')),
               (mp.mpc('0.9', '0.1'), -1 / mp.e - mp.mpc('0', '1e-8'))]
    if negative_x:
        targets.append((-mp.mpf('0.7'), mp.mpf('0.3') if sign == 1 else -mp.mpf('0.2')))
    for x, z in targets:
        w = mp.lambertw(z)
        c = 1 if w.real >= 0 else -1
        yield pars | dict(x=x, a=z / x**n, c=mp.mpf('1.3') * c)


def check_case(row):
    source = freeze(term(row['integrand']))
    points, routes, worst = 0, Counter(), mp.mpf(0)
    for sign in (1, -1):
        result = select(source, sign)
        routes.update(result.rules)
        for env in sample_points(source, sign):
            worst = max(worst, check_derivative(source, result, env))
            points += 1
    return dict(id=row['id'], points=points, max_relative_error=mp.nstr(worst, 6), routes=dict(routes))
