#!/usr/bin/env python3
"""Check the Q1/Q3/Q4 written matches and order traces for the 55 work inputs.

Reads only the designated section-1 IDs, and never uses stored answers.
Checks the normalized half-power pattern and the Q4 coefficient selectors.
Analytic domains and the full Rubi downvalue sequence are out of scope.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import re

from check_released_overlaps import shared
from rubi_extension_match import at, eval_term, freeze, match, power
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
        assert sum(1 for t in remaining if at(t, 'Power') and t[2] == Fraction(-1, 2)) == 1, key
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
    for rule, count in sorted(counts.items()):
        print(f'{rule}: {count} written matches along traces')
    for rule, count in sorted(bases.items()):
        print(f'{rule}: {count} terminal orders')


if __name__ == '__main__':
    main()
