#!/usr/bin/env python3
"""Check literal M matches and the released handoff to the C pole rule."""
import argparse
import csv
from fractions import Fraction
import json
from pathlib import Path
import re

from check_released_overlaps import shared
from check_work_orders import residuals
from rubi_extension_match import at, eval_term, freeze, match, mul
from rubi_restated import term


def read(source):
    return freeze(term(source))


def normal(tree, env=None):
    if not isinstance(tree, tuple):
        return eval_term(tree, env or {})
    head, *args = tree
    args = tuple(normal(a, env) for a in args)
    if head == 'Simplify':
        # Only used here on the numeric ratio (m+1)/n.
        assert isinstance(args[0], (Fraction, int))
        return args[0]
    if head == 'Power' and args[1] == -1 and at(args[0], 'Power'):
        base, exponent = args[0][1:]
        if isinstance(exponent, Fraction):
            return ('Power', base, -exponent)
    return eval_term((head, *args), {})


def guard(tree, env):
    head, *args = tree
    if head in ('And', 'Or'):
        return (all if head == 'And' else any)(guard(a, env) for a in args)
    if head == 'Not':
        return not guard(args[0], env)
    if head in ('EqQ', 'NeQ'):
        lhs, rhs = (normal(t, env) for t in args)
        return (lhs == rhs) == (head == 'EqQ')
    return normal(tree, env) is True


def candidates(pattern, conditions, source):
    return [env for env in match(normal(pattern), source, {'x': 'x'}) if guard(conditions, env)]


def check_mobius(work, written):
    rules = {name.removeprefix('rubiExtension03_06MobiusLogQuotient'): r for name, r in written.items()
             if name.startswith('rubiExtension03_06MobiusLogQuotient')}
    for key, variant in ((51237, ''), (51238, 'Reciprocal')):
        body = normal(read(work[key]))
        stationary = 'Stationary'+variant
        values = {'a': 1, 'b': 1, 'c': 3, 'd': 3} if not variant else {'a': 3, 'b': 3, 'c': 1, 'd': 1}
        for source, name in ((body, variant), (normal(body, values), stationary)):
            hits = {}
            for suffix, r in rules.items():
                envs = candidates(freeze(r.pattern[1]), freeze(r.guards), source)
                if envs:
                    hits[suffix] = envs
            assert hits.keys() == {name} and len(hits[name]) == 1, (key, name, hits)
            env, = hits[name]
            assert env['k'] == 1
            assert not list(residuals(eval_term(freeze(rules[name].result), env)))


def read_released(file, ids):
    rules = {}
    with (shared.ROOT / 'data' / file).open() as stream:
        for row in csv.DictReader(stream, delimiter='\t'):
            section = re.search(r'/(3\.[34]) ', row['section'])
            key = (section[1], row['rule']) if section else None
            if key not in ids:
                continue
            body, binder = row['pattern'].removesuffix(']').rsplit(', ', 1)
            assert body.startswith('Int[') and binder == 'x_symbol', row['pattern']
            body = re.sub(r'(?<=\w)\.(?=\s*[,\]])', '_.', body.removeprefix('Int['))
            rules[ids[key]] = (read(body), ('And', *read(row['conditions'])[1:]), read(row['result']))
    assert set(rules) == set(ids.values())
    return rules


def released_transition(rule, source):
    pattern, conditions, rhs = rule
    # Binding the same variable name in different rules is harmless: each
    # substitution is made once, not recursively into its own replacements.
    env, = candidates(pattern, conditions, source)
    def simplify_numeric(tree):
        if not isinstance(tree, tuple):
            return tree
        head, *args = tree
        if head == 'Simplify':
            return normal(tree, env)
        return (head, *map(simplify_numeric, args))
    return eval_term(simplify_numeric(rhs), env)


def check_cube(work, written):
    # Same two written releases in their raw and converted numbering.
    converted = read_released('rubi-rules.tsv', {('3.4', '6'): 'Subst', ('3.3', '10'): 'Parts'})
    raw = read_released('rubi-release-rules.tsv', {('3.4', '9'): 'Subst', ('3.3', '10'): 'Parts'})
    source = normal(read(work[52334]))
    first = released_transition(converted['Subst'], source)
    assert first == released_transition(raw['Subst'], source)
    log = normal(read('a+b*Log[c*(d+e*x)^n]'))
    subst_child = mul(('Power', 'x', -10), ('Power', log, 2))
    assert first == mul(-3, ('Subst', ('Int', subst_child, 'x'), 'x', ('Power', 'x', Fraction(-1, 3))))
    parts = released_transition(converted['Parts'], subst_child)
    assert parts == released_transition(raw['Parts'], subst_child)
    assert list(residuals(parts)) == [normal(read('x^(-9)*(a+b*Log[c*(d+e*x)^n])/(d+e*x)'))]
    # The x^-1 child of the documented partial fraction split. Test both
    # orientations and confirm that a missing intercept cannot enter C.
    r = written['rubiExtension03_04AffineLogAtZero']
    pattern, guards = freeze(r.pattern[1]), freeze(r.guards)
    pole = mul(('Power', 'x', -1), log)
    # The aligned origin pole has the same affine child. The extension need
    # not replace the released quadratic substitution to reach that child.
    quadratic_pole = normal(read('(a+b*Log[c*(d+e*x^2)^n])/x'))
    origin = mul(Fraction(1, 2), ('Subst', ('Int', pole, 'x'), 'x', ('Power', 'x', 2)))
    assert released_transition(converted['Subst'], quadratic_pole) == origin
    assert released_transition(raw['Subst'], quadratic_pole) == origin
    for d, e, expected in ((2, 3, True), (2, -3, False), (0, 3, False)):
        envs = candidates(pattern, guards, normal(pole, {'d': d, 'e': e}))
        assert bool(envs) == expected, (d, e, envs)
        if envs:
            env, = envs
            assert not list(residuals(eval_term(freeze(r.result), env)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    path = parser.parse_args().corpus
    if path.name != 'work.json':
        parser.error('supply only the work corpus')
    work = {row['id']: row['integrand'] for row in json.loads(path.read_text())}
    written = {r.name: r for r in shared.read_rules()}
    check_mobius(work, written)
    check_cube(work, written)
    print('2 M work matches, 2 stationary matches, and C substitution, parts and pole matches; aligned origin handoff')


if __name__ == '__main__':
    main()
