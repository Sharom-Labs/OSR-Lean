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
from fractions import Fraction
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
                                  freeze, integer, match, mul, power, WrittenConditionExcluded,
                                  check_with_redispatch)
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
        if at(base, 'Multiply') and integer(exponent):
            return mul(*(normalize(('Power', v, exponent)) for v in base[1:]))
        return power(base, expand_linear(exponent))
    if h in ('Add', 'Multiply'):
        return expand_linear((h, *xs)) if all(free_of(a, 'x') for a in xs) else (
            add(*xs) if h == 'Add' else mul(*xs))
    if h == 'Sqrt':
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


def rate_zero(k):
    if not isinstance(k, Number):
        zero, regular = rate_zero(-1), release_value('1.1.1.1', 16, dict(x='x', a=1, m=k))
        return Solved(('IfZero', add(k, 1), zero.expr, regular.expr), zero.rules + regular.rules)
    return release_value('1.1.1.1', 15 if k == -1 else 16, dict(x='x', a=1, m=k))


def release_value(section, number, env):
    return Solved(eval_term(release()[section, number][1], env), (f'release:{section}#{number}',))


def elementary_moment(r, k):
    # Normalize Exp to E^... and bind the release affine/exponential schemas
    # with zero intercepts, unit scales and $UseGamma=False. The recursion is
    # lifted from the actual 2.1 #2 RHS, not a separately coded primitive.
    if r == 0:
        return rate_zero(k)
    if not (integer(k) and k >= 0):
        return None
    ans = release_value('2.3', 1, {'x': 'x', 'F': 'E', 'n': 1,
                    'v': mul(r, 'x'), 'D': lambda _v, _x: r})
    for i in range(1, int(k) + 1):
        low = ans
        ans = release_value('2.1', 2, dict(x='x', F='E', b=1, c=0, d=1, e=0,
                                           f=1, g=r, n=1, m=i, Int=lambda *_: low.expr))
        ans = Solved(ans.expr, ans.rules + low.rules)
    if not isinstance(r, Number):
        zero = rate_zero(k)
        return Solved(('IfZero', r, zero.expr, ans.expr), ans.rules + zero.rules)
    return ans


def elementary_source(env, key, sign):
    # Written specializations of the terminating elementary §8.9 rules.
    # In particular #35 must not divide by a possibly zero symbolic p.
    if 'Jacobian' not in key:
        return None
    u = env['u']
    m = 0 if u == 1 else 1 if u == 'x' else u[2]
    p, n = env.get('p', 0), env['n']
    env = env | {'m': m, 'p': p}
    if p == 0 and m == 0 and n == 1:
        return release_value('8.9', 11, env | {'b': env['a'], 'a': 0})
    if m == -1:
        if p == 0 and sign == 1:
            return release_value('8.9', 30 if n == 1 else 33, env)
        if isinstance(p, Number) and p != 0:
            return release_value('8.9', 35, env)
    nr = normalize(add(m, 1))
    if 'c' in env and normalize(add(nr, mul(n, add(p, -1)))) == 0:
        if m == 0:
            return release_value('8.9', 22, env)
        if isinstance(nr, Number) and nr != 0:
            return release_value('8.9', 36, env)
    return None


def moment(body):
    body = normalize(body)
    factors = body[1:] if at(body, 'Multiply') else () if body == 1 else (body,)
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


def split_constant(body):
    if not at(body, 'Multiply'):
        return 1, body
    const = [a for a in body[1:] if free_of(a, 'x')]
    moving = [a for a in body[1:] if not free_of(a, 'x')]
    return mul(*const), mul(*moving)


def select(body, sign, substitutions=None, *, prefer_release=True):
    # Only these substitutions may specialize symbolic parameters. The
    # matcher never infers nonresonance from an unknown IntegerQ.
    body = normalize(eval_term(body, substitutions or {}))
    const, body = split_constant(body)
    if free_of_head(body, 'ProductLog'):
        res = moment(body)  # e.g. p=0 eliminated the whole W factor
        return Solved(mul(const, res.expr), res.rules)
    for key, pat, rhs, guards in proposed():
        if not key.endswith('PositiveChart' if sign == 1 else 'NegativeChart'):
            continue
        for env in match(pat, body, {'x': 'x', **UTILITIES}):
            if eval_term(guards, env) is not True:
                continue
            chart = eval_term(rhs, env)
            if prefer_release and (short := elementary_source(env, key, sign)) is not None:
                return Solved(('ConditionalExpression', mul(const, short.expr), chart[2]), short.rules)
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

            return Solved(mul(const, resolve(chart)), tuple(used))
    raise OpenCase('no monomial ProductLog pattern')


def evaluate(t, env):
    if not isinstance(t, tuple):
        if isinstance(t, (mp.mpf, mp.mpc)):
            return t
        if isinstance(t, Number):
            return mp.mpf(t.numerator) / t.denominator
        return {'E': mp.e, 'Pi': mp.pi, **env}[t]
    h, *xs = t
    if h == 'ConditionalExpression':
        if not evaluate(xs[1], env):
            raise WrittenConditionExcluded(xs[1])
        return evaluate(xs[0], env)
    if h == 'IfZero':
        return evaluate(xs[1] if evaluate(xs[0], env) == 0 else xs[2], env)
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
                Sqrt=mp.sqrt, AppellF1=mp.appellf1, HypergeometricPFQ=mp.hyper,
                Atan=mp.atan, Cos=mp.cos, Sin=mp.sin, EllipticF=mp.ellipf,
                EllipticE=mp.ellipe, EllipticPi=mp.ellippi, List=lambda *s: list(s),
                Unequal=lambda x, y: x != y, Less=lambda x, y: x < y,
                LessEqual=lambda x, y: x.real <= y.real, Not=lambda a: not a)[h](*a)


def check_derivative(body, result, env):
    x = env['x']
    want = evaluate(body, env)
    evaluate(result.expr, env)  # A derivative probe need not sample its center.
    got = mp.diff(lambda t: evaluate(result.expr, env | {'x': t}), x)
    error = abs(got - want) / max(1, abs(want))
    if not mp.isfinite(error) or error > mp.mpf('1e-35'):
        raise AssertionError(f'derivative error {mp.nstr(error)} with {env}: {result.rules}')
    return error


def exact_excluded_order(condition, parameters):
    """Recognize the written 1F1 exclusion, not arbitrary failed domains."""
    clauses = condition[1:] if at(condition, 'And') else (condition,)
    for guard in clauses:
        if not at(guard, 'Not') or len(guard) != 2 or not at(guard[1], 'And') or len(guard[1]) != 3:
            continue
        integer_guard, nonpositive = guard[1][1:]
        if not at(integer_guard, 'Element') or len(integer_guard) != 3 or integer_guard[2] != 'Integers':
            continue
        order = integer_guard[1]
        if nonpositive != ('LessEqual', order, 0):
            continue
        exact = normalize(eval_term(order, parameters))
        if integer(exact) and exact <= 0:
            return exact
    return None


def check_probe(body, result, sign, env, exact_parameters):
    # Keep the original source and evaluation point. Only redispatch the
    # integral using exact supplied orders; don't round a numeric probe or
    # attempt to cross a failed source/coordinate cut.
    pars = {k: v for k, v in exact_parameters.items() if k in ('m', 'n', 'p')
            and isinstance(v, Number)}

    def alternative(condition):
        if exact_excluded_order(condition, pars) is not None:
            return select(body, sign, pars)
        return None

    return check_with_redispatch(result, lambda candidate: check_derivative(body, candidate, env), alternative)


def source_parameters(body, sign):
    _, body = split_constant(normalize(body))
    for key, pat, _, guards in proposed():
        if key.endswith('PositiveChart' if sign == 1 else 'NegativeChart'):
            for env in match(pat, body, {'x': 'x', **UTILITIES}):
                if eval_term(guards, env) is True:
                    return env
    raise OpenCase('no monomial ProductLog pattern')


def free_of_head(t, head):
    return not isinstance(t, tuple) or (t[0] != head and all(free_of_head(x, head) for x in t[1:]))


BASE = {'n': 3, 'm': 4, 'p': Fraction(3, 10), 'd': Fraction(7, 5), 'c': 1}


def sample_points(body, sign, pars, *, full):
    bindings = source_parameters(body, sign)
    n = evaluate(bindings['n'], pars)
    u = bindings['u']
    weight = 0 if u == 1 else 1 if u == 'x' else evaluate(u[2], pars)
    real = all(mp.im(v) == 0 for v in pars.values())
    negative_x = real and n == mp.floor(n.real) and weight == mp.floor(weight.real)
    # Choose the argument, then freeze a. This tests either source sign without
    # changing parameters during differentiation. c*w is positive at real
    # samples even for genuinely fractional p.
    targets = [(mp.mpc('0.8', '0.2'), mp.mpc(sign * mp.mpf('0.18'), '0.11'))]
    if real:
        targets.append((mp.mpf('0.9'), mp.mpf('0.4') if sign == 1 else -mp.mpf('0.16')))
    if full:
        targets.extend([(mp.mpc('0.9', '-0.1'), -1 / mp.e + mp.mpc('0', '1e-8')),
                        (mp.mpc('0.9', '0.1'), -1 / mp.e - mp.mpc('0', '1e-8')),
                        (mp.mpc('0.9', '0.1'), -sign * mp.mpf('0.15') + mp.mpc('0', '1e-8'))])
        if negative_x:
            targets.append((-mp.mpf('0.7'), mp.mpf('0.3') if sign == 1 else -mp.mpf('0.2')))
    for x, z in targets:
        w = mp.lambertw(z)
        c = 1 if w.real >= 0 else -1
        yield pars | dict(x=x, a=z / x**n, c=mp.mpf('1.3') * c)


def specializations(source):
    binds = source_parameters(source, 1)
    if not free_of(source, 'm'):
        yield 'zero-rate', {'m': -1}
    u = binds['u']
    m = 0 if u == 1 else 1 if u == 'x' else u[2]
    n = eval_term(binds['n'], BASE)
    p = binds.get('p', 0)
    if p == 'p' and free_of(m, 'p'):
        r = (eval_term(m, BASE) + 1) / Fraction(n)
        for s in (-2, 0, 2):
            yield f'order {s}', {'p': s - r}
    elif m == 'm':
        for s in (-2, 0, 2):
            yield f'order {s}', {'m': n * (s - eval_term(p, BASE)) - 1}
    elif p == 'p' and not free_of(m, 'p'):
        for c in (0, -1):
            if eval_term(m, BASE | {'p': c}) == -1:
                yield 'zero-rate', {'p': c}
                break


def check_case(row):
    # Parse the same literal arithmetic supplied to the matcher, but compare
    # the derivative against the original tree (not its normalized rewrite).
    source = freeze(term(row['integrand']))
    points, routes, worst = 0, Counter(), mp.mpf(0)
    details = Counter()
    for sign in (1, -1):
        result = select(source, sign)
        routes.update(result.rules)
        for env in sample_points(source, sign, {k: evaluate(v, {}) for k, v in BASE.items()}, full=True):
            error, specialized = check_probe(source, result, sign, env, BASE)
            worst = max(worst, error)
            if specialized is not None:
                routes.update(specialized.rules)
                details['resonance redispatch'] += 1
            points += 1
            details['written'] += 1
        if any(not free_of(source, v) for v in ('m', 'n', 'p')):
            pars = BASE | {'m': mp.mpc('2.3', '0.2'), 'n': mp.mpc('2.4', '-0.1'),
                           'p': mp.mpc('0.3', '0.25')}
            for env in sample_points(source, sign, pars, full=False):
                worst = max(worst, check_derivative(source, result, env))
                points += 1
                details['complex parameters'] += 1
        for label, values in specializations(source):
            pars = BASE | values
            # Keep scales symbolic: sample_points sets a and c on each chart.
            specialized = select(source, sign, {k: v for k, v in pars.items() if k in ('m', 'n', 'p')})
            routes.update(specialized.rules)
            for env in sample_points(source, sign, {k: evaluate(v, {}) for k, v in pars.items()}, full=False):
                worst = max(worst, check_derivative(source, specialized, env))
                points += 1
                details[label] += 1
    return dict(id=row['id'], points=points, max_relative_error=mp.nstr(worst, 6),
                routes=dict(routes), coverage=dict(details))


CORPUS = Path.home() / '.cache/symrs/cas-suite/summer-2024/cas_integration_tests.db'


def corpus_cases(path, *, held_aside):
    # No stored answers, grades beyond the F filter, or other CAS columns.
    # Never return the other partition to a caller.
    uri = path.resolve().as_uri() + '?mode=ro'
    with sqlite3.connect(uri, uri=True) as db:
        for i, cmd in db.execute('''select global_integral_number, command_in_rubi
            from main where output_folder like '%/358_8.9' and rubi_grade like 'F%'
            order by global_integral_number'''):
            aside = int.from_bytes(sha256(re.sub(r'\d+', '#', cmd).encode()).digest(), 'big') % 4 == 0
            if aside != held_aside:
                continue
            if not cmd.startswith('Int[') or not cmd.endswith(',x]'):
                raise ValueError(f'{i}: unexpected Rubi command wrapper')
            yield dict(id=i, integrand=cmd[4:-3])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--corpus', type=Path, default=CORPUS)
    ap.add_argument('--held-aside', action='store_true', help='replay the sealed bucket after freezing the rules')
    args = ap.parse_args()
    cases = list(corpus_cases(args.corpus, held_aside=args.held_aside))
    expected = 19 if args.held_aside else 46
    if len(cases) != expected:
        ap.error(f'expected {expected} cases, found {len(cases)}')
    results = []
    with mp.workdps(65):
        for case in cases:
            try:
                results.append(check_case(case))
            except (OpenCase, WrittenConditionExcluded, AssertionError) as e:
                results.append(case | {'open': str(e)})
    print(json.dumps(results, indent=2))


if __name__ == '__main__':
    main()
