#!/usr/bin/env python3
"""Check E work matches and their released exponential/polylogarithm children.

This is a literal trace check, not a full dispatch replay or a domain check.
The work inputs with symbolic coefficients are checked on the named direct
route and on concrete representatives of the applicable real selectors.
"""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import re

from check_work_orders import residuals
from check_released_overlaps import selector, shared
from rubi_extension_match import at, eval_term, freeze, match, mul, power
from rubi_restated import term

PREFIX = 'rubiExtension03_05'
WORK = {
    'Tan': {52568: 0, 52586: 3, 52587: 2, 52588: 1, 52589: 0},
    'Cot': {52573: 0, 52592: 3, 52593: 2, 52594: 1, 52595: 0},
    'Tanh': {52578: 0, 52598: 3, 52599: 2, 52601: 0},
    'Coth': {52583: 0, 52607: 0},
}
# Section and row numbers in the raw release snapshot and the converted table.
LADDER = {'Log': ('3.5', '14', '7'), 'Weighted': ('8.8', '26', '22'),
          'Unweighted': ('8.8', '25', '21')}


def released_rules(file, col):
    keys = {(v[0], v[col]): name for name, v in LADDER.items()}
    rules = {}
    with (shared.ROOT / 'data' / file).open() as stream:
        for row in csv.DictReader(stream, delimiter='\t'):
            section = re.search(r'/([0-9.]+) [^/]*$', row['section'])
            key = (section[1], row['rule']) if section else None
            if key not in keys:
                continue
            body, binder = row['pattern'].removesuffix(']').rsplit(', ', 1)
            assert body.startswith('Int[') and binder == 'x_symbol', row['pattern']
            body = re.sub(r'(?<=\w)\.(?=\s*[,\]])', '_.', body.removeprefix('Int['))
            # Specialize the written rule at the omitted outer exponent 1.
            # The restricted matcher does not backtrack this nested Power.
            exponent = 'n' if keys[key] == 'Log' else 'p'
            pattern, count = omit_outer_power(freeze(term(body)), exponent+'_.')
            assert count == 1, row['pattern']
            rules[keys[key]] = (pattern, freeze(term(row['conditions'])),
                                freeze(term(row['result'])), exponent)
    assert rules.keys() == LADDER.keys()
    return rules


def omit_outer_power(tree, exponent):
    if not isinstance(tree, tuple):
        return tree, 0
    if at(tree, 'Power') and tree[2] == exponent and at(tree[1], 'Power') and tree[1][1] == 'F_':
        return tree[1], 1
    children = [omit_outer_power(t, exponent) for t in tree[1:]]
    return (tree[0], *(t for t, _ in children)), sum(count for _, count in children)


def exp_as_power(tree):
    if not isinstance(tree, tuple):
        return tree
    head, *args = tree
    if head == 'Exp':
        return ('Power', 'E', exp_as_power(args[0]))
    return (head, *map(exp_as_power, args))


def apply_released(rule, body, order, degree):
    pattern, guards, rhs, exponent = rule
    bindings = [env for env in match(pattern, body, {'x': 'x'})
                if all(eval_term(g, env) is True for g in guards[1:])]
    assert bindings, (pattern, body)
    env = bindings[0] | {exponent: 1}
    assert env['F'] == 'E' and env['b'] != 0, env
    if order:
        assert env['m'] == order, env
    if degree is not None:
        assert env['n'] == degree, env
    result = eval_term(rhs, env)
    children = list(residuals(result))
    if not order:
        assert not children
        return result, None
    assert len(children) == 1, children
    affine = eval_term(freeze(term('f+g*x' if degree is None else 'e+f*x')), env)
    letter_raw = '(-e)*((F^(c*(a+b*x)))^n)' if degree is None else 'd*((F^(c*(a+b*x)))^p)'
    letter = eval_term(freeze(term(letter_raw)), env)
    next_degree = 2 if degree is None else degree + 1
    assert children[0] == mul(power(affine, order-1), ('PolyLog', next_degree, letter)), children
    return result, children[0]


def written_bindings(rule, source):
    pattern, guards = freeze(rule.pattern[1]), freeze(rule.guards)
    return [env for env in match(pattern, source, {'x': 'x'}) if selector(guards, env) is True]


def apply_written(written, name, source, values, order, residual_count):
    # Match from the top of the written E block. In particular an
    # applicable complement or reflection must precede the direct chart.
    matches = ((key, envs) for key, rule in written.items()
               if (envs := written_bindings(rule, source)))
    first, bindings = next(matches, (None, []))
    assert first == name, (name, first, source)
    candidates = [env for env in bindings if (env.get('m') == order if order else 'm' not in env)
                  and all(env[k] == v for k, v in values.items())]
    assert len(candidates) == 1, (name, source, candidates)
    # Normalize Log[1] for the zero-letter residual in the a=b case.
    result = freeze(written[first].result)
    children = [child for child in residuals(eval_term(result, candidates[0]))
                if not contains_zero_log(child)]
    assert len(children) == residual_count, children
    return children


def contains_zero_log(child):
    return child == ('Log', 1) or (at(child, 'Multiply') and ('Log', 1) in child[1:])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    path = parser.parse_args().corpus
    if path.name != 'work.json':
        parser.error('supply only the work corpus')
    written = {r.name.removeprefix(PREFIX): r for r in shared.read_rules() if r.name.startswith(PREFIX)}
    raw = released_rules('rubi-release-rules.tsv', 1)
    converted = released_rules('rubi-rules.tsv', 2)
    work = {row['id']: row['integrand'] for row in json.loads(path.read_text())}
    counts = Counter()

    def walk(children, order, tally):
        for child in children:
            body = exp_as_power(child)
            degree = None
            for m in range(order, -1, -1):
                key = 'Log' if degree is None else 'Weighted' if m else 'Unweighted'
                actual, next_child = apply_released(raw[key], body, m, degree)
                assert (actual, next_child) == apply_released(converted[key], body, m, degree)
                body = next_child
                degree = 2 if degree is None else degree+1
                tally[key] += 1

    def trace(rule, source, values, order, child_count):
        children = apply_written(written, rule, source, values, order, child_count)
        counts['written matches'] += 1
        walk(children, order, counts)

    for head, orders in WORK.items():
        for key, order in orders.items():
            source = eval_term(freeze(term(work[key])), {})
            suffix = 'Weight' if order else 'Base'
            trace(head+'LogExponential'+suffix, source, {'a': 'a', 'b': 'b', 'c': 'c', 'd': 'd'}, order,
                  2 if order else 0)
            if head in ('Tan', 'Cot'):
                values = {'a': mul(-1 if head == 'Tan' else 1, 'I'), 'b': 1}
                trace(head+'LogMonomial'+suffix, eval_term(source, values), values, order,
                      1 if order else 0)
            if head == 'Tanh':
                for a, b, children in ((2, 3, 2), (1, 1, 1)):
                    # Try the reflected route at a<b and a=b, respectively.
                    values = {'a': a, 'b': b}
                    trace('TanhLogExponentialReflected'+suffix, eval_term(source, values), values, order,
                          children if order else 0)
            if head == 'Coth':
                for name, a, b in (('ComplementBoth', 3, 1), ('ComplementDenominator', 1, 2),
                                   ('ComplementDenominator', 1, -1), ('MonomialNumerator', 1, 1)):
                    values = {'a': a, 'b': b}
                    trace('CothLog'+name, eval_term(source, values), values, 0, 0)
    # A reciprocal result has the same selectors as the direct result. Its
    # analytic result condition is not decided by the symbolic matcher.
    # Check the released path separately for every reciprocal residual shape.
    alternate = Counter()
    for head in WORK:
        source = freeze(term(f'(e+f*x)^2*Log[a+b*{head}[c+d*x]]'))
        for orientation in ('DR', 'RD', 'RR'):
            rule = written[f'{head}LogExponentialWeightChart{orientation}']
            envs = written_bindings(rule, eval_term(source, {}))
            assert envs and all(env['m'] == 2 for env in envs), (head, orientation, envs)
            children = list(residuals(eval_term(freeze(rule.result), envs[0])))
            assert len(children) == 2, children
            walk(children, 2, alternate)
    assert alternate == {'Log': 24, 'Weighted': 24, 'Unweighted': 24}, alternate
    monomial = Counter()
    for head, a in (('Tan', mul(-1, 'I')), ('Cot', 'I'), ('Tanh', 1), ('Coth', 1)):
        source = freeze(term(f'(e+f*x)^2*Log[a+b*{head}[c+d*x]]'))
        for orientation in 'DR':
            rule = written[f'{head}LogExponentialMonomialWeightChart{orientation}']
            envs = written_bindings(rule, eval_term(source, {'a': a, 'b': 1}))
            assert envs and all(env['m'] == 2 for env in envs), (head, orientation, envs)
            children = list(residuals(eval_term(freeze(rule.result), envs[0])))
            assert len(children) == 1, children
            walk(children, 2, monomial)
    assert monomial == {'Log': 8, 'Weighted': 8, 'Unweighted': 8}, monomial
    print(f'{sum(map(len, WORK.values()))} E work inputs')
    for key, count in counts.items():
        print(f'{key}: {count}')
    print('Alternate-chart steps:', dict(alternate))
    print('Reflected monomial-chart steps:', dict(monomial))


if __name__ == '__main__':
    main()
