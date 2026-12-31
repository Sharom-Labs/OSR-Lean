#!/usr/bin/env python3
"""Check the Q1/Q3/Q4 written matches and order traces for the 55 work inputs.

Reads only the designated section-1 IDs, and never uses stored answers.
Checks normalized half powers, Q4 selectors, and released bare continuations.
Analytic domains and the full Rubi downvalue sequence are out of scope.
"""
import argparse
import csv
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import comb
from pathlib import Path
import re

from check_released_overlaps import selector, shared
from rubi_extension_match import add, at, eval_term, freeze, match, mul, power
from rubi_restated import term

RULES = ('LowerXOrder', 'RaiseXOrder', 'FirstXOrder')
PREFIX = 'rubiExtension03_04'
TERMINALS = {
    'Q4 even': ('ArcsinhBasePositiveQuadratic', 'ExteriorArcsinhBase', 'CircularArcsinhPair'),
    'Q4 reciprocal': ('ArctanhBaseInward', 'ArctanhBaseOutward', 'ExteriorArctanhPair'),
}
TERMINAL_RULES = {name for names in TERMINALS.values() for name in names}


def signed_half_power(tree):
    if not isinstance(tree, tuple):
        return tree
    head, *args = tree
    args = list(map(signed_half_power, args))
    if (head == 'Power' and isinstance(args[1], int) and at(args[0], 'Power')
            and isinstance(args[0][2], Fraction)):
        # Integer powers of the principal half-power do not choose a
        # new branch; in particular this reads 1/Sqrt[Q] as Q^(-1/2).
        return power(args[0][1], args[0][2] * args[1])
    return (head, *args)


def normalize(tree):
    if not isinstance(tree, tuple):
        return tree
    head, *args = tree
    args = list(map(normalize, args))
    if head == 'Sqrt':
        return power(args[0], Fraction(1, 2))
    return signed_half_power(eval_term((head, *args), {}))


def work_orders():
    plan = Path(__file__).with_name('plan.md').read_text()
    section = plan.split('## 1. Aligned quadratic', 1)[1].split('**Baseline.**', 1)[0]
    result = {}
    for order, count, ids in re.findall(r'^\| (−?\d+) \| (\d+) \| ([0-9, ]+) \|$', section, re.M):
        ids = list(map(int, ids.split(', ')))
        assert len(ids) == int(count) and not result.keys() & set(ids)
        result.update((key, int(order.replace('−', '-'))) for key in ids)
    assert len(result) == 55
    return result


def order_trace(order):
    while order > 1:
        # At r=-1/2 the lowering divisor is g*m.
        child = order - 2
        assert abs(child) < abs(order)
        yield 'LowerXOrder', order
        order = child
    while order < -1:
        child = order + 2
        assert abs(child) < abs(order)
        yield 'RaiseXOrder', order
        if order == -2:
            # At r=-1/2, m+2*r+3=0; the m=0 log child vanishes.
            yield 'bare only', child
            return
        order = child
    yield {1: 'FirstXOrder', 0: 'Q4 even', -1: 'Q4 reciprocal'}[order], order


def at_order(remaining, order):
    if order == 0:
        factors = remaining
    else:
        factors = [*remaining, power('x', order)]
    return ('Multiply', *factors)


def at_terminal(remaining, order):
    radical, = (t for t in remaining if at(t, 'Power') and t[2] == Fraction(-1, 2))
    log, = (t for t in remaining if t != radical)
    root = ('Sqrt', radical[1])
    denominator = root if order == 0 else ('Multiply', 'x', root)
    return ('Multiply', log, ('Power', denominator, -1))


def terminal_specializations(remaining, order, pattern):
    body = at_terminal(remaining, order)
    env, = match(pattern, body, {'x': 'x'})
    symbols = []
    for name in ('f', 'g'):
        coeff = env[name]
        if not isinstance(coeff, int):
            assert coeff in (name, ('Multiply', -1, name)), env
            symbols.append(name)
    # The terminal selectors split nonzero symbolic coefficients by sign.
    # Test one representative of each sign, not analytic root guards.
    for signs in product((-1, 1), repeat=len(symbols)):
        values = dict(zip(symbols, signs))
        yield at_terminal([eval_term(t, values) for t in remaining], order)


def residuals(tree):
    if isinstance(tree, tuple):
        if at(tree, 'Int'):
            assert len(tree) == 3 and tree[2] == 'x', tree
            yield tree[1]
        else:
            for child in tree[1:]:
                yield from residuals(child)


def has_log(tree):
    return isinstance(tree, tuple) and (at(tree, 'Log') or any(map(has_log, tree[1:])))


# Raw release row, converted row, and the continuation on each order.
BARE_ROUTES = {
    'resonance': ('1.1.2.2', '3', '3'),
    'square': ('1.1.2.2', '4', '5'),
    'raise': ('1.1.2.2', '6', '7'),
    'lower': ('1.1.2.2', '23', '24'),
    'hyperbolic': ('1.1.2.1', '16', '17'),
    'circular': ('1.1.2.1', '17', '18'),
    'even-quotient': ('1.1.2.1', '18', '19'),
    'rational-positive': ('1.1.2.1', '10', '11'),
    'rational-negative': ('1.1.2.1', '11', '12'),
    'rational-inward': ('1.1.2.1', '13', '14'),
    'rational-outward': ('1.1.2.1', '14', '15'),
    'affine-power': ('1.1.1.1', '23', '4'),
    'affine-expand': ('1.1.1.2', '21', '12'),
    'affine-raise': ('1.1.1.2', '20', '11'),
    'affine-root': ('1.1.1.2', '43', '40'),
}


def bare_released_tables():
    out = []
    for idx, file in enumerate(('rubi-release-rules.tsv', 'rubi-rules.tsv'), start=1):
        keys = {(v[0], v[idx]): name for name, v in BARE_ROUTES.items()}
        rows = {}
        with (shared.ROOT / 'data' / file).open() as stream:
            for row in csv.DictReader(stream, delimiter='\t'):
                section = re.search(r'/([0-9.]+) [^/]*$', row['section'])
                key = (section[1], row['rule']) if section else None
                if key not in keys:
                    continue
                body, binder = row['pattern'].removesuffix(']').rsplit(', ', 1)
                assert body.startswith('Int[') and binder == 'x_symbol', row['pattern']
                body = re.sub(r'(?<=\w)\.(?=\s*[,\]])', '_.', body.removeprefix('Int['))
                pattern = normalize(freeze(term(body)))
                guards = freeze(term(row['conditions']))
                rows[keys[key]] = (pattern, guards[1:], freeze(term(row['result'])))
        assert rows.keys() == BARE_ROUTES.keys()
        out.append(rows)
    return out


def bare_guard(guard, env):
    if at(guard, 'IntLinearQ'):
        # The release disjunct IntegersQ[4*m,4*n] at the root substitution.
        *_, m, n, _ = eval_term(guard, env)
        return m == Fraction(-1, 2) and n == -1
    if at(guard, 'FractionQ'):
        return isinstance(a := eval_term(guard[1], env), Fraction) and a.denominator != 1
    if at(guard, 'LeQ') or at(guard, 'LtQ') or at(guard, 'GtQ'):
        def number(t):
            if at(t, 'Denominator'):
                return Fraction(eval_term(t[1], env)).denominator
            return eval_term(t, env)
        pairs = list(map(number, guard[1:]))
        if all(isinstance(a, (int, Fraction)) for a in pairs):
            return all({'LeQ': a <= b, 'LtQ': a < b, 'GtQ': a > b}[guard[0]]
                       for a, b in zip(pairs, pairs[1:]))
    if at(guard, 'Or'):
        return any(bare_guard(g, env) for g in guard[1:])
    if at(guard, 'IntBinomialQ'):
        # The release disjunct RationalQ[m] && IntegersQ[n,2*p].
        _, _, _, _, n, m, p, _ = eval_term(guard, env)
        return isinstance(m, (int, Fraction)) and n == 2 and 2*p == -1
    if at(guard, 'ILtQ') and at(guard[1], 'Simplify'):
        # This selector simplifies only a rational number on the work lattice.
        a = eval_term(guard[1][1], env)
        assert isinstance(a, (int, Fraction))
        return a == int(a) and a < guard[2]
    if at(guard, 'PosQ') or at(guard, 'NegQ'):
        a = eval_term(guard[1], env)
        assert isinstance(a, (int, Fraction))
        return a > 0 if at(guard, 'PosQ') else a < 0
    return selector(guard, env) is True


def bare_route(body, name, release):
    pattern, guards, result = release[name]
    envs = [env for env in match(pattern, body, {'x': 'x'}) if all(bare_guard(g, env) for g in guards)]
    assert len(envs) == 1, (body, name, envs)
    env = envs[0] | {'Denominator': lambda v: Fraction(v).denominator}
    return eval_term(result, env)


def bare_rational(a, b, tables, counts):
    assert a != 0 and b != 0
    name = ('rational-positive' if a > 0 else 'rational-negative') if a*b > 0 else (
        'rational-inward' if a > 0 else 'rational-outward')
    body = power(add(a, mul(b, power('x', 2))), -1)
    result = bare_route(body, name, tables[0])
    assert result == bare_route(body, name, tables[1]) and not list(residuals(result))
    counts[name] += 1


def bare_affine_trace(f, g, order, tables, counts):
    linear = add(f, mul(g, 'x'))
    body = mul(power('x', order), power(linear, Fraction(-1, 2)))
    name = ('affine-expand' if order > 0 else 'affine-power' if not order else
            'affine-root' if order == -1 else 'affine-raise')
    results = [bare_route(body, name, table) for table in tables]
    counts[name] += 1
    if order == 0:
        assert results[0] == results[1] and not list(residuals(results[0]))
    elif order > 0:
        assert results == [('Int', ('ExpandIntegrand', body, 'x'), 'x')]*2
        # ExpandIntegrand's finite polynomial-in-the-affine-base case:
        # x^j = ((f+g*x)-f)^j / g^j. Numeric constants are immaterial
        # for the affine primitive selector, but the child powers are not.
        for k in range(order+1):
            coeff = mul(comb(order, k), power(mul(-1, f), order-k), power(g, -order))
            assert coeff != 0
            child = power(linear, k-Fraction(1, 2))
            closed = [bare_route(child, 'affine-power', table) for table in tables]
            assert closed[0] == closed[1] and not list(residuals(closed[0]))
            counts['affine-power'] += 1
    elif order < -1:
        child = mul(power('x', order+1), power(linear, Fraction(-1, 2)))
        assert results[0] == results[1] and list(residuals(results[0])) == [child]
        bare_affine_trace(f, g, order+1, tables, counts)
    else:
        # The square-root substitution has a rational quadratic child.
        expected = power(add(mul(-1, f, power(g, -1)), mul(power(g, -1), power('x', 2))), -1)
        assert results[0] == results[1] and list(residuals(results[0])) == [expected]
        for a in (-1, 1):
            for b in (-1, 1):
                bare_rational(-a*b, b, tables, counts)


def bare_released_trace(radical, order, tables, counts):
    body = mul(radical, power('x', order))
    if order == 0:
        coeffs, = match(freeze(term('f_+g_.*x_^2')), radical[1], {'x': 'x'})
        symbols = {k: v for k, v in coeffs.items() if k in ('f', 'g')}
        for sign_values in bare_sign_examples(symbols):
            sample = eval_term(body, sign_values)
            f, g = (eval_term(coeffs[k], sign_values) for k in ('f', 'g'))
            name = 'even-quotient' if f < 0 else 'hyperbolic' if g > 0 else 'circular'
            result = bare_route(sample, name, tables[0])
            assert result == bare_route(sample, name, tables[1])
            assert list(residuals(result)) == ([normalize(freeze(term(f'1/(1-({g})*x^2)')))]
                                               if f < 0 else [])
            counts[name] += 1
            if f < 0:
                bare_rational(1, -g, tables, counts)
        return
    name = ('resonance' if order == -2 else 'square' if order % 2
            else 'lower' if order > 0 else 'raise')
    result = bare_route(body, name, tables[0])
    assert result == bare_route(body, name, tables[1]), (body, name)
    children = list(residuals(result))
    counts[name] += 1
    if name == 'resonance':
        assert not children, (body, result)
    elif name == 'square':
        env, = match(freeze(term('f_+g_.*x_^2')), radical[1], {'x': 'x'})
        linear = eval_term(freeze(term('f+g*x')), env)
        child = mul(power('x', (order-1)//2), power(linear, Fraction(-1, 2)))
        assert result == mul(Fraction(1, 2), ('Subst', ('Int', child, 'x'), 'x', ('Power', 'x', 2)))
        bare_affine_trace(env['f'], env['g'], (order-1)//2, tables, counts)
    else:
        next_order = order-2 if name == 'lower' else order+2
        assert children == [mul(radical, power('x', next_order))], (body, result)
        bare_released_trace(radical, next_order, tables, counts)


def bare_sign_examples(symbols):
    names = [k for k, v in symbols.items() if not isinstance(v, (int, Fraction))]
    for signs in product((-1, 1), repeat=len(names)):
        yield dict(zip(names, signs))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('corpus', type=Path)
    path = ap.parse_args().corpus
    if path.name != 'work.json':
        ap.error('supply only the work corpus')
    expected = work_orders()
    written = {r.name.removeprefix(PREFIX): (freeze(r.pattern[1]), freeze(r.guards), freeze(r.result))
               for r in shared.read_rules() if r.name in [PREFIX + n for n in set(RULES) | TERMINAL_RULES]}
    assert written.keys() == set(RULES) | TERMINAL_RULES
    counts, bases, seen = Counter(), Counter(), set()
    bare_counts, release = Counter(), bare_released_tables()
    for row in json.loads(path.read_text()):
        key = row['id']
        if key not in expected:
            continue
        assert key not in seen
        seen.add(key)
        source = normalize(freeze(term(row['integrand'])))
        assert at(source, 'Multiply')
        factors = source[1:]
        monomial = [t for t in factors if t == 'x' or (at(t, 'Power') and t[1] == 'x')]
        remaining = [t for t in factors if t not in monomial]
        assert len(monomial) <= 1 and len(remaining) == 2, key
        radical, = (t for t in remaining if at(t, 'Power') and t[2] == Fraction(-1, 2))
        order = 0 if not monomial else 1 if monomial[0] == 'x' else monomial[0][2]
        assert order == expected[key], key
        for rule, m in order_trace(order):
            if rule in RULES:
                lhs, guards, result = written[rule]
                body = at_order(remaining, m)
                candidates = [env for env in match(lhs, body, {'x': 'x'}) if eval_term(guards, env) is True]
                assert candidates, (key, rule, m)
                children = list(residuals(eval_term(result, candidates[0])))
                if rule == 'FirstXOrder':
                    assert not children, (key, rule, children)
                elif rule == 'RaiseXOrder' and m == -2:
                    assert len(children) == 1 and not has_log(children[0]), (key, rule, children)
                else:
                    next_order = m-2 if rule == 'LowerXOrder' else m+2
                    assert len(children) == 2, (key, rule, children)
                    log_children = [child for child in children if has_log(child)]
                    assert log_children == [normalize(at_order(remaining, next_order))], (key, rule, children)
                if rule != 'FirstXOrder':
                    bare_order = m if rule == 'LowerXOrder' else m+2
                    bare_child = mul(radical, power('x', bare_order))
                    assert [child for child in children if not has_log(child)] == [bare_child]
                    bare_released_trace(radical, bare_order, release, bare_counts)
                counts[rule] += 1
        if rule in TERMINALS:
            for specialization in terminal_specializations(remaining, m, written[TERMINALS[rule][0]][0]):
                selected = []
                for name in TERMINALS[rule]:
                    lhs, guards, result = written[name]
                    candidates = [env for env in match(lhs, specialization, {'x': 'x'})
                                  if eval_term(guards, env) is True]
                    if candidates:
                        assert all(not list(residuals(eval_term(result, env))) for env in candidates), key
                        selected.append(name)
                assert len(selected) == 1, (key, rule, specialization, selected)
                counts[selected[0]] += 1
        bases[rule] += 1
    assert seen == expected.keys()
    print(f'{len(seen)} normalized aligned inputs')
    for name, count in sorted(bare_counts.items()):
        print(f'{name}: {count} released bare steps')
    for rule, count in sorted(counts.items()):
        print(f'{rule}: {count} written matches along traces')
    for rule, count in sorted(bases.items()):
        print(f'{rule}: {count} terminal orders')


if __name__ == '__main__':
    main()
