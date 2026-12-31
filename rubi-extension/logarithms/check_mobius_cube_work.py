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
from rubi_extension_match import add, at, eval_term, freeze, match, mul, power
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
    if head == 'RationalFunctionQ':
        # Only the rational weight y^-9/(d+e*y) enters this selector.
        return normal(args[0], env) == env.get('_rational_weight') and args[1] == 'x'
    return normal(tree, env) is True


def candidates(pattern, conditions, source, context=None):
    return [env for env in match(normal(pattern), source, {'x': 'x'} | (context or {}))
            if guard(conditions, env)]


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
            section = re.search(r'/([0-9.]+) [^/]*$', row['section'])
            key = (section[1], row['rule']) if section else None
            if key not in ids:
                continue
            body, binder = row['pattern'].removesuffix(']').rsplit(', ', 1)
            assert body.startswith('Int[') and binder == 'x_symbol', row['pattern']
            body = re.sub(r'(?<=\w)\.(?=\s*[,\]])', '_.', body.removeprefix('Int['))
            rules[ids[key]] = (read(body), ('And', *read(row['conditions'])[1:]), read(row['result']))
    assert set(rules) == set(ids.values())
    return rules


def released_transition(rule, source, utilities=None):
    pattern, conditions, rhs = rule
    # Binding the same variable name in different rules is harmless: each
    # substitution is made once, not recursively into its own replacements.
    envs = candidates(pattern, conditions, source, utilities)

    def simplify_numeric(tree, env):
        if not isinstance(tree, tuple):
            return tree
        head, *args = tree
        if head == 'Simplify':
            return normal(tree, env)
        return (head, *(simplify_numeric(t, env) for t in args))

    results = {eval_term(simplify_numeric(rhs, env), env) for env in envs}
    assert len(results) == 1, (pattern, source, results)
    return results.pop()


# Raw 4.17.3.0 and converted table numbering for the released C ladder.
C_LADDER = {
    'Subst': ('3.4', '9', '6'), 'Parts': ('3.3', '10', '10'),
    'LogExpand': ('3.3', '30', '57'), 'Coincident': ('3.3', '2', '2'),
    'LogSquare': ('3.1.2', '1', '1'), 'LogParts': ('3.3', '7', '7'),
    'PoleParts': ('3.3', '6', '6'), 'PoleDilog': ('3.1.3', '5', '2'),
    'BareExpand': ('1.1.1.2', '22', '13'), 'BareSplit': ('1.1.1.2', '15', '3'),
    'BarePower': ('1.1.1.1', '16', '2'), 'BareLog': ('1.1.1.1', '15', '1'),
    'BareAffineLog': ('1.1.1.1', '22', '3'),
}


def rational_children(d, e, order, log=1):
    """The geometric-series partial fractions for x^-order/(d+e*x)."""
    d, e = Fraction(d), Fraction(e)
    q = add(d, mul(e, 'x'))
    coefficients = [(-e)**j/d**(j+1) for j in range(order)]
    last = (-e)**order/d**order
    # Multiply by x^order*(d+e*x): the polynomial is identically 1.
    assert d*coefficients[0] == 1
    assert all(d*b+e*a == 0 for a, b in zip(coefficients, coefficients[1:]))
    assert e*coefficients[-1]+last == 0
    return add(*(mul(c, power('x', j-order), log) for j, c in enumerate(coefficients)),
               mul(last, power(q, -1), log))


def check_cube_children(log, tables):
    # The original source parameters are free. The two concrete ratio
    # signs exercise the extension and released dilogarithm charts.
    for d, e in ((2, 3), (2, -3)):
        q = add(d, mul(e, 'x'))
        inv = power(q, -1)
        log_d = normal(log, {'d': d, 'e': e})
        weight = mul(power('x', -9), inv)

        def route(name, body, utilities=None):
            raw, converted = (released_transition(table[name], body, utilities) for table in tables)
            assert raw == converted, (name, body, raw, converted)
            return raw

        expanded = rational_children(d, e, 9, log_d)

        def expand_log(factor, weight_arg, x):
            assert (factor, weight_arg, x) == (log_d, weight, 'x')
            return expanded

        result = route('LogExpand', mul(weight, log_d), {
            '_rational_weight': weight, 'ExpandIntegrand': expand_log,
            'SumQ': lambda body: at(body, 'Add'), 'Condition': lambda value, holds: value if holds else None,
        })
        assert result == ('Int', expanded, 'x')
        # Constant-factor and sum linearity leave exactly these integrals.
        def factors(body):
            return {mul(*(t for t in s[1:] if not isinstance(t, (int, Fraction))))
                    for s in body[1:] if at(s, 'Multiply')}

        expected = {mul(power('x', j), log_d) for j in range(-9, 0)} | {mul(inv, log_d)}
        assert factors(result[1]) == expected
        coin = route('Coincident', mul(inv, log_d))
        monomial_log = normal(read('(a+b*Log[c*x^n])/x'))
        assert coin == mul(power(e, -1), ('Subst', ('Int', monomial_log, 'x'), 'x', q))
        assert not list(residuals(route('LogSquare', monomial_log)))

        for m in range(-9, -1):
            child = mul(power('x', m+1), inv)
            parts = route('LogParts', mul(power('x', m), log_d))
            assert list(residuals(parts)) == [child]
            if m == -2:
                assert set(residuals(route('BareSplit', child))) == {power('x', -1), inv}
            else:
                partial = rational_children(d, e, -m-1)

                def expand_bare(body, x):
                    assert (body, x) == (child, 'x')
                    return partial

                assert route('BareExpand', child, {'ExpandIntegrand': expand_bare}) == ('Int', partial, 'x')
                assert factors(partial) == {power('x', j) for j in range(m+1, 0)} | {inv}
                for j in range(m+1, -1):
                    assert not list(residuals(route('BarePower', power('x', j))))
        assert not list(residuals(route('BareLog', power('x', -1))))
        assert not list(residuals(route('BareAffineLog', inv)))
        if e < 0:
            pole_parts = route('PoleParts', mul(power('x', -1), log_d))
            sub_child = mul(('Log', mul(Fraction(-e, d), 'x')), inv)
            assert list(residuals(pole_parts)) == [sub_child]
            released = route('PoleDilog', sub_child)
            assert released == mul(Fraction(-1, e), ('PolyLog', 2, add(1, mul(Fraction(e, d), 'x'))))


def check_cube(work, written):
    # Same two written releases in their raw and converted numbering.
    raw, converted = [read_released(file, {(row[0], row[i]): name for name, row in C_LADDER.items()})
                      for i, file in enumerate(('rubi-release-rules.tsv', 'rubi-rules.tsv'), 1)]
    source = normal(read(work[52334]))
    first = released_transition(converted['Subst'], source)
    assert first == released_transition(raw['Subst'], source)
    log = normal(read('a+b*Log[c*(d+e*x)^n]'))
    subst_child = mul(('Power', 'x', -10), ('Power', log, 2))
    assert first == mul(-3, ('Subst', ('Int', subst_child, 'x'), 'x', ('Power', 'x', Fraction(-1, 3))))
    parts = released_transition(converted['Parts'], subst_child)
    assert parts == released_transition(raw['Parts'], subst_child)
    assert list(residuals(parts)) == [normal(read('x^(-9)*(a+b*Log[c*(d+e*x)^n])/(d+e*x)'))]
    check_cube_children(log, (raw, converted))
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
    print('2 M work matches, 2 stationary matches, and C substitution, partial fractions and both pole paths; aligned origin handoff')


if __name__ == '__main__':
    main()
