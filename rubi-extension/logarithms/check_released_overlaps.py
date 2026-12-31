#!/usr/bin/env python3
"""Screen the separate already-solved corpus for literal overlaps at the top level and after linearity.

This is not a Rubi dispatcher or a no-regression result. It reuses the
restricted ordered/flat pattern fragment, checks no released result, and does
not model other normalization or general symbolic selectors.
"""
import argparse
import csv
import json
import re
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
import check_rubi_extension as shared
from rubi_extension_match import at, eval_term, free_of, freeze, match, mul, power
from rubi_restated import term


def use_heads(tree):
    if not isinstance(tree, tuple):
        return set()
    h, *args = tree
    heads = {h} if h in {'Log', 'Tan', 'Cot', 'Tanh', 'Coth'} else set()
    for t in args:
        heads.update(use_heads(t))
    return heads


def normal(tree):
    if not isinstance(tree, tuple):
        return tree
    h, *args = tree
    args = tuple(map(normal, args))
    if h == 'Sqrt' and len(args) == 1:
        return power(args[0], Fraction(1, 2))
    if h == 'Power' and isinstance(args[1], int) and at(args[0], 'Power'):
        base, exponent = args[0][1:]
        if isinstance(exponent, Fraction):
            return power(base, exponent*args[1])
    return eval_term((h, *args), {})


def value(tree, env):
    if at(tree, 'Simplify'):
        result = value(tree[1], env)
        if isinstance(result, (Fraction, int)):
            return result
    return eval_term(tree, env)


def selector(tree, env):
    head, *args = tree
    if head in ('And', 'Or'):
        values = [selector(a, env) for a in args]
        if head == 'And':
            return False if False in values else None if None in values else True
        return True if True in values else None if None in values else False
    if head in ('EqQ', 'NeQ'):
        lhs, rhs = (eval_term(a, env) for a in args)
        return (lhs == rhs) == (head == 'EqQ')
    if head == 'Not':
        result = selector(args[0], env)
        return None if result is None else not result
    if head == 'IntegerQ':
        return all(isinstance(v := value(a, env), (int, Fraction)) and int(v) == v for a in args)
    if head == 'RationalQ':
        return all(isinstance(value(a, env), (int, Fraction)) for a in args)
    if head == 'GtQ':
        lhs, rhs = (value(a, env) for a in args)
        if isinstance(lhs, (int, Fraction)) and isinstance(rhs, (int, Fraction)):
            return lhs > rhs
        return None
    if head == 'LeQ':
        lhs, rhs = (eval_term(a, env) for a in args)
        if isinstance(lhs, (int, Fraction)) and isinstance(rhs, (int, Fraction)):
            return lhs <= rhs
        return None
    result = eval_term(tree, env)
    return result if isinstance(result, bool) else None


def released_precedence(file, section, numbers):
    rules = {}
    with (shared.ROOT / 'data' / file).open() as stream:
        for row in csv.DictReader(stream, delimiter='\t'):
            if f'/{section} ' not in row['section'] or row['rule'] not in numbers:
                continue
            body, binder = row['pattern'].removesuffix(']').rsplit(', ', 1)
            assert body.startswith('Int[') and binder == 'x_symbol'
            body = re.sub(r'(?<=\w)\.(?=\s*[,\]])', '_.', body.removeprefix('Int['))
            guards = freeze(term(row['conditions']))
            rules[row['rule']] = (normal(freeze(term(body))), ('And', *guards[1:]))
    assert rules.keys() == set(numbers)
    return rules


def first_released(body, rules, numbers):
    for n in numbers:
        pattern, guards = rules[n]
        if any(selector(guards, env) is True for env in match(pattern, body, {'x': 'x'})):
            return n
    return None


def linearity_children(body):
    """Possible children after sum splitting or removing free factors.

    IntSum/IntTerm can also solve an affine power directly. These candidates
    overapproximate which children could reach other released downvalues.
    """
    if at(body, 'Add'):
        return [t for t in body[1:] if not free_of(t, 'x')]
    if at(body, 'Multiply'):
        nonfree = [t for t in body[1:] if not free_of(t, 'x')]
        if nonfree and len(nonfree) != len(body)-1:
            return [mul(*nonfree)]
    return []


def linearity_descendants(body):
    seen, pending = {body}, linearity_children(body)
    while pending:
        child = pending.pop()
        if child not in seen:
            seen.add(child)
            pending.extend(linearity_children(child))
            yield child


def matching_rules(body, rules):
    heads = use_heads(body)
    for rule_id, required, pattern, guards in rules:
        if required - heads:
            continue
        for env in match(pattern, body, {'x': 'x'}):
            try:
                applicable = selector(guards, env)
            except (ValueError, IndexError, TypeError, ArithmeticError):
                applicable = None
            yield rule_id, applicable



AFFINE_PARTS = 'integration.rubiExtension03_04AffinePowerLogParts'

# Previously identified selectors, checked by id rather than just by a
# histogram: a change in dispatch can preserve the aggregate counts.
EXPECTED_AFFINE = {
    **dict.fromkeys((51839, 51845, 51847, 51849), '9'),
    **dict.fromkeys((51838, 51840, 51844, 51846, 51848), '10'),
    **dict.fromkeys((52021, 52022, 52026, 52027), '18'),
}

AFFINE_DIRECT = 'integration.rubiExtension03_04AffineLogAtZeroDirectChart'
AFFINE_POLES = set(range(51343, 51356)) - {51347, 51353}
QUADRATIC_POLES = {f'integration.rubiExtension03_04SimplePoleChart{a}{b}{sign}'
                   for a in 'DR' for b in 'DR' for sign in ('Minus', 'Plus')}
QUADRATIC_POLE_IDS = {51843, 52025, 52066}

# Nearby release cases singled out by the compatibility plan. Some do not
# occur in this corpus; check every one that is present and report the scope.
RELEASE_NEIGHBORS = (set(range(52329, 52334)) | set(range(52335, 52339)) |
                     set(range(52566, 52586)) |
                     {52590, 52591, 52596, 52597, 52602, 52603, 52608, 52609})


def verify_screen(ids, counts, hits, earlier, undecided, errors, child_hits,
                  child_undecided, child_unplaced):
    assert len(ids) == counts['rows'] == counts['parsed'] == 3114, counts
    assert not (errors or child_undecided or child_unplaced)
    assert undecided == (dict.fromkeys(AFFINE_POLES, {'integration.rubiExtension03_04AffineLogAtZero'}) |
                         dict.fromkeys(QUADRATIC_POLE_IDS, {
                             'integration.rubiExtension03_04SimplePoleConjugateRoots',
                             'integration.rubiExtension03_04SimplePoleRealRoots'})), undecided
    assert len(hits) == len(earlier) == len(EXPECTED_AFFINE) + len(AFFINE_POLES) + len(QUADRATIC_POLE_IDS)
    assert {k: hits[k] for k in EXPECTED_AFFINE} == dict.fromkeys(EXPECTED_AFFINE, {AFFINE_PARTS}), hits
    assert {k: earlier[k] for k in EXPECTED_AFFINE} == EXPECTED_AFFINE, earlier
    assert all(hits[k] == {AFFINE_DIRECT} and earlier[k].startswith('3.3/') for k in AFFINE_POLES), earlier
    assert all(hits[k] == QUADRATIC_POLES and earlier[k] == '3.4/17' for k in QUADRATIC_POLE_IDS), earlier
    print('Earlier pole selectors:', {k: earlier[k] for k in sorted(AFFINE_POLES | QUADRATIC_POLE_IDS)})
    assert not child_hits, child_hits
    with (shared.ROOT / 'data' / 'rubi-extension.tsv').open() as stream:
        ledger = {r['id']: r for r in csv.DictReader(stream, delimiter='\t')}
    assert 'After released 3.4 rules 9, 10 and 18' in ledger[AFFINE_PARTS]['placement']
    assert all('§3.3 rules 3–6' in ledger[k]['placement'] for k in {AFFINE_DIRECT, 'integration.rubiExtension03_04AffineLogAtZero'})
    assert all('§3.4 rule 17' in ledger[k]['placement'] for k in QUADRATIC_POLES | undecided[51843])
    neighbors = ids & RELEASE_NEIGHBORS
    assert neighbors and not (neighbors & (hits.keys() | child_hits.keys()))
    print(f'{len(neighbors)}/{len(RELEASE_NEIGHBORS)} specified release neighbors present and disjoint in the screen')

def main():
    arg = argparse.ArgumentParser()
    arg.add_argument('corpus', type=Path)
    source = arg.parse_args().corpus
    if source.name != 'already-solved.json':
        arg.error('supply the already-solved corpus only')
    rules = []
    for rule in shared.read_rules():
        if rule.name.startswith('rubiExtension03_'):
            body = normal(freeze(rule.pattern[1]))
            rules.append((rule.id, use_heads(body), body, freeze(rule.guards)))
    raw = released_precedence('rubi-release-rules.tsv', '3.4', ('9', '10', '18'))
    converted = released_precedence('rubi-rules.tsv', '3.4', ('6', '7', '14'))
    raw_ids = {'9': '6', '10': '7', '18': '14'}
    pole_tables = {
        section: [released_precedence(file, section, numbers) for file, numbers in
                  zip(('rubi-release-rules.tsv', 'rubi-rules.tsv'), variants)]
        for section, variants in {'3.3': (('3','4','5','6'), ('3','4','5','6')),
                                  '3.4': (('17',), ('13',))}.items()
    }
    counts = Counter()
    ids = set()
    earlier = {}
    hits, undecided, errors = {}, {}, {}
    child_hits, child_undecided, child_unplaced = {}, {}, {}
    for row in json.loads(source.read_text()):
        key, integrand = row['id'], row['integrand']
        counts['rows'] += 1
        ids.add(key)
        try:
            body = normal(freeze(term(integrand)))
        except (ValueError, IndexError, TypeError, ArithmeticError) as err:
            errors[key] = type(err).__name__
            continue
        counts['parsed'] += 1
        for rule_id, applicable in matching_rules(body, rules):
            if applicable is True:
                hits.setdefault(key, set()).add(rule_id)
                if rule_id == AFFINE_PARTS:
                    first = first_released(body, raw, raw_ids)
                    assert first is not None, (key, rule_id)
                    assert raw_ids[first] == first_released(body, converted, raw_ids.values()), key
                    earlier[key] = first
                elif rule_id == AFFINE_DIRECT or rule_id in QUADRATIC_POLES:
                    section = '3.3' if rule_id == AFFINE_DIRECT else '3.4'
                    r1, r2 = pole_tables[section]
                    n1 = first_released(body, r1, sorted(r1))
                    n2 = first_released(body, r2, sorted(r2))
                    assert n1 and n2 == ('13' if n1 == '17' else n1), (key, rule_id, n1, n2)
                    earlier[key] = f'{section}/{n1}'
            elif applicable is not False:
                undecided.setdefault(key, set()).add(rule_id)
        for child in linearity_descendants(body):
            counts['children'] += 1
            for rule_id, applicable in matching_rules(child, rules):
                if applicable is True:
                    child_hits.setdefault(key, set()).add(rule_id)
                    first = first_released(child, raw, raw_ids)
                    if rule_id != AFFINE_PARTS or first is None:
                        child_unplaced.setdefault(key, set()).add(rule_id)
                    else:
                        assert raw_ids[first] == first_released(child, converted, raw_ids.values()), key
                elif applicable is not False:
                    child_undecided.setdefault(key, set()).add(rule_id)
    print(f"{counts['parsed']}/{counts['rows']} parsed")
    print(f"{counts['children']} descendant bodies after linearity")
    for label, group in [('literal overlap', hits), ('unevaluated selector', undecided),
                         ('child overlap', child_hits), ('child without checked precedence', child_unplaced),
                         ('unevaluated child selector', child_undecided)]:
        print(f'{len(group)} inputs: {label}')
        for key, names in sorted(group.items()):
            print(f'  {key}: {", ".join(sorted(names))}')
    print('Earlier §3.4 selectors for affine parts:', dict(sorted(Counter(earlier[k] for k in EXPECTED_AFFINE).items())))
    print(f'{len(errors)} parse failures')
    for key, error in sorted(errors.items()):
        print(f'  {key}: {error}')
    verify_screen(ids, counts, hits, earlier, undecided, errors, child_hits,
                  child_undecided, child_unplaced)


if __name__ == '__main__':
    main()
