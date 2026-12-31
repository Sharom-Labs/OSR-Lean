#!/usr/bin/env python3
"""One pass over held-aside integrands against the frozen logarithm rules.

Counts closed local paths on concrete regular representatives. This is not
full Rubi dispatch and makes no claim for inputs that require a normalization
or continuation outside the checked fragment. Never reads reference answers.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path

from check_exponential_work import LADDER, apply_released, exp_as_power, released_rules
from check_released_overlaps import selector, shared, use_heads
from check_rule_witnesses import check, I, mp, scale, value
from check_work_orders import bare_released_tables, bare_released_trace, normalize, residuals
from rubi_extension_match import at, eval_term, freeze, free_of, match, mul
from rubi_restated import term


def names(tree):
    if isinstance(tree, str):
        return {tree} - {'x', 'I', 'E', 'Pi'}
    if isinstance(tree, tuple):
        return set().union(*(names(t) for t in tree[1:]))
    return set()


def assignments(params):
    """A fixed set of exact coefficient representatives, independent of inputs."""
    common = dict(a=3, b=1, c=2, d=1, e=1, f=2, g=1, h=1, n=1, p=1, q=1, r=1, s=1)
    for changes in ({}, {'d': 3, 'e': 2, 'g': -1}, {'c': -2, 'd': -1, 'e': 3, 'f': -2},
                    {'a': 1, 'f': 1, 'g': -1}, {'a': -3, 'b': -2, 'c': -1, 'e': -2}):
        yield {k: (common | changes).get(k, 1) for k in sorted(params)}


@lru_cache(maxsize=4096)
def slopes_ready(expr, x):
    try:
        return mp.isfinite(value(expr, {}, x, x))
    except (AssertionError, ArithmeticError, KeyError, TypeError, ValueError):
        return False


class Replay:
    def __init__(self, rules):
        self.rules = []
        for rule in rules:
            if rule.name.startswith('rubiExtension03_'):
                pattern = normalize(freeze(rule.pattern[1]))
                self.rules.append((rule.name, pattern, use_heads(pattern), freeze(rule.guards), freeze(rule.result)))
        self.bare = bare_released_tables()
        self.exp = [released_rules(file, col) for col, file in
                    enumerate(('rubi-release-rules.tsv', 'rubi-rules.tsv'), 1)]

    @lru_cache(maxsize=1024)
    def exp_closes(self, body):
        def has_exp(t):
            return at(t, 'Exp') or (isinstance(t, tuple) and any(map(has_exp, t[1:])))
        factors = body[1:] if at(body, 'Multiply') else (body,)
        logs = [t for t in factors if at(t, 'Log') and has_exp(t)]
        if len(logs) != 1:
            return False
        weights = [t for t in factors if t not in logs and not free_of(t, 'x')]
        if not weights:
            m = 0
        elif len(weights) == 1:
            m = weights[0][2] if at(weights[0], 'Power') else 1
        else:
            return False
        if not isinstance(m, int) or not 0 <= m <= 8:
            return False
        variant = exp_as_power(mul(*logs, *weights))
        try:
            degree = None
            child = variant
            for order in range(m, -1, -1):
                key = 'Log' if degree is None else 'Weighted' if order else 'Unweighted'
                assert key in LADDER
                step, following = apply_released(self.exp[0][key], child, order, degree)
                assert (step, following) == apply_released(self.exp[1][key], child, order, degree)
                if following is None:
                    return True
                child = following
                degree = 2 if degree is None else degree + 1
        except (AssertionError, ArithmeticError, KeyError, TypeError, ValueError):
            return False
        return False

    @lru_cache(maxsize=1024)
    def bare_closes(self, body):
        factors = body[1:] if at(body, 'Multiply') else (body,)
        rad = [f for f in factors if at(f, 'Power') and f[2] == Fraction(-1, 2)]
        if len(rad) != 1:
            return False
        powers = [f for f in factors if f != rad[0]]
        if not powers:
            order = 0
        elif powers == ['x']:
            order = 1
        elif len(powers) == 1 and at(powers[0], 'Power') and powers[0][1] == 'x':
            order = powers[0][2]
        else:
            return False
        if not isinstance(order, int) or abs(order) > 40:
            return False
        try:
            bare_released_trace(rad[0], order, self.bare, Counter())
        except (AssertionError, ArithmeticError, StopIteration, TypeError, ValueError):
            return False
        return True

    def cube_path(self, body, x):
        cube = normalize(freeze(term('x^2*(a_.+b_.*Log[c_.*(d_+e_.*x^(-1/3))^p_.])^2')))
        for env in match(cube, body, {'x': 'x'}):
            if any(not free_of(env[k], 'x') for k in 'abcdep'):
                continue
            a, b, c, d, e, p = (value(env[k], {}, x) for k in 'abcdep')
            beta = b*p
            if not (d and e and beta):
                continue
            y0 = mp.power(x, -mp.mpf(1)/3)
            z0 = -e*y0/d
            released = mp.im(z0) != 0 or mp.re(z0) > 0
            # Evaluate the parts and partial-fraction recurrences of
            # CubeRootLogSquare, not a quadrature stand-in for this case.
            def answer(t):
                y = mp.power(t, -mp.mpf(1)/3)
                q = d+e*y
                L = a+b*mp.log(c*mp.power(q, p))
                z = -e*y/d
                J = (L*mp.log(z)+beta*mp.polylog(2, 1-z) if released else
                     (L-beta*mp.log(1-z))*mp.log(y)-beta*mp.polylog(2, z))
                rational = mp.log(q)/e
                contracted = L**2/(2*beta*e)
                for m in range(-1, -10, -1):
                    if m == -1:
                        log_m, power_m = J, mp.log(y)
                    else:
                        log_m = (y**(m+1)*L-beta*e*rational)/(m+1)
                        power_m = y**(m+1)/(m+1)
                    rational = (power_m-e*rational)/d
                    contracted = (log_m-e*contracted)/d
                return (y**(-9)*L**2-2*beta*e*contracted)/3
            check('cube-root log square', answer, lambda t: value(body, {}, t), x, complex_direction=True)
            return ('rubiExtension03_04InverseCubeRootLogSquare',), None
        return None

    @lru_cache(maxsize=4096)
    def path(self, body, x, *, child=False, trail=()):
        if body in trail or len(trail) >= 18:
            return None, 'no descending continuation in the checked fragment'
        if not slopes_ready(body, x):
            return None, 'no sampled regular point'
        trail = (*trail, body)
        if not child and (cube := self.cube_path(body, x)) is not None:
            return cube
        if child and (free_of(body, 'x') or self.bare_closes(body) or self.exp_closes(body)):
            return (), None
        heads = use_heads(body)
        if not heads:
            return None, 'no checked bare continuation'
        reason = 'no written match'
        for name, pat, required, guards, rhs in self.rules:
            if required - heads:
                continue
            for env in match(pat, body, {'x': 'x'}):
                try:
                    if selector(guards, env) is not True:
                        continue
                    result = eval_term(rhs, env)
                    children = list(residuals(result))
                    if not slopes_ready(result, x):
                        reason = 'no accepted result chart in sampled representatives'
                        continue
                except (AssertionError, ArithmeticError, KeyError, TypeError, ValueError):
                    reason = 'unsupported written result or selector'
                    continue
                # `value` supplies a local primitive for each residual. Count
                # the path only when the residual can also be closed separately.
                paths = [self.path(c, x, child=True, trail=trail)[0] for c in children]
                if any(p is None for p in paths):
                    reason = 'unclosed residual in the checked fragment'
                    continue
                check(name, lambda t: value(result, {}, t, x), lambda t: value(body, {}, t), x,
                      complex_direction=True)
                return (name, *(n for p in paths for n in p)), None
        if child:
            if at(body, 'Add'):
                parts = body[1:]
            elif at(body, 'Multiply') and any(free_of(t, 'x') for t in body[1:]):
                parts = (mul(*(t for t in body[1:] if not free_of(t, 'x'))),)
            else:
                parts = ()
            if parts:
                subs = [self.path(t, x, child=True, trail=trail)[0] for t in parts]
                if all(p is not None for p in subs):
                    return tuple(n for p in subs for n in p), None
        return None, reason


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('--work-self-test', action='store_true')
    args = parser.parse_args()
    expected = 'work.json' if args.work_self_test else 'kept-aside.json'
    if args.corpus.name != expected:
        parser.error(f'expected {expected}')
    replay = Replay(shared.read_rules())
    totals = Counter()
    points = tuple(scale(a) + I*scale(b) for a, b in
                   ((Fraction(1, 3), Fraction(1, 8)), (Fraction(3, 4), Fraction(1, 7)), (3, Fraction(1, 5))))
    for row in json.loads(args.corpus.read_text()):
        key = row['id']
        try:
            source = normalize(freeze(term(row['integrand'])))
        except (AssertionError, ArithmeticError, TypeError, ValueError):
            print(key, 'unsupported input syntax')
            totals['unsupported input syntax'] += 1
            continue
        # Require one closed path at each of three points. Parameters are
        # unchanged across those points; charts may differ from point to point.
        found = None
        reasons = set()
        for env in assignments(names(source)):
            body = normalize(eval_term(source, env))
            trials = [replay.path(body, x) for x in points]
            if all(path is not None for path, _ in trials):
                found = sorted({name.removeprefix('rubiExtension03_') for path, _ in trials for name in path})
                break
            reasons.update(reason for _, reason in trials if reason)
        if found:
            print(key, 'closed:', ', '.join(found))
            totals['closed'] += 1
        else:
            print(key, 'not closed:', '; '.join(sorted(reasons)))
            totals['not closed'] += 1
    print(dict(totals))
    if args.work_self_test:
        assert totals == {'closed': 74, 'not closed': 9}, totals


if __name__ == '__main__':
    main()
