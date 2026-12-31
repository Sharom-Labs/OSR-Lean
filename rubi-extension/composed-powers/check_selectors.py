#!/usr/bin/env python3
"""Restricted ordered/flat screen: source and linearity residuals, not a dispatcher."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'scripts'), str(ROOT / 'rubi-extension/logarithms')]
from check_released_overlaps import linearity_descendants, matching_rules, normal
from check_rubi_extension import read_rules
from rubi_extension_composed_powers import PREFIX
from rubi_extension_match import freeze
from rubi_restated import term


def load_rules():
    return [(r.name.removeprefix(PREFIX), set(), normal(freeze(r.pattern[1])), freeze(r.guards))
            for r in read_rules() if r.name.startswith(PREFIX)]


def parse(body):
    # Multiplicative inversion can expose an integer outer power only on
    # the second pass. This does not move a fractional power over a product.
    return normal(normal(freeze(term(body))))


def screen(body, rules):
    hits = {}
    for name, yes in matching_rules(body, rules):
        if yes is not False:
            hits[name] = True if yes is True or hits.get(name) is True else None
    return hits


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('corpus', nargs='?', type=Path)
    inputs = arg.parse_args().corpus
    rules = load_rules()
    examples = {
        'x^(1/3)/(x-2)^2': ('DirectPole', 'ReciprocalPole'),
        'x^(-3)*(2+3*(4+x^2)^(-1))^(1/2)': ('InnerPower', 'Lattice'),
        '(e*x)^(3*n-1)*(a+b*(c+d*x^n)^q)^p': ('PositiveLattice', 'Lattice'),
        '1/(x^3*(c+d*Sqrt[a+b*x^2])^(3/2))': ('InnerPower',),
        'x^2*(c+d*Sqrt[a+b*x^2])^(1/2)': ('SignedConic', 'SignedConicAppell'),
        '(a+b/(c+d*x^n)^2)^p/x': ('ReciprocalSquareSplit', 'ReciprocalSquare'),
        'x^m*(a+b/(c+d*x))^p': ('LinearReciprocal',),
    }
    for body, expected in examples.items():
        actual = screen(parse(body), rules)
        assert all(actual.get(name) is True for name in expected), (body, actual, expected)
    for body, excluded in [('x^2/(x-2)^2', 'DirectPole'), ('(2+3*x^(-1))^(1/2)', 'Lattice'),
                           ('x^2*(2+3*(4+x^2)^(-1))^(1/2)', 'Lattice'),
                           ('x^(-1)*(2+3*(4+x^2)^(3/2))^(1/2)', 'PositiveLattice'),
                           ('x^3*(c+d*Sqrt[a+b*x^2])^(1/2)', 'SignedConic'),
                           ('x^(-2)*(a+b/(c+d*x^n)^2)^p', 'ReciprocalSquare'),
                           ('x^3*(a+b/(c+d*x))^p', 'LinearReciprocal')]:
        actual = screen(parse(body), rules)
        assert excluded not in actual, (body, actual)
    print('Positive and negative selector witnesses passed')
    if inputs is None:
        return
    assert inputs.name == 'already-solved.json', inputs.name
    rows = json.loads(inputs.read_text())
    assert len(rows) == len({row['id'] for row in rows}) == 325
    counts = Counter()
    for row in rows:
        body = parse(row['integrand'])
        for desc in (False, True):
            for node in linearity_descendants(body) if desc else (body,):
                hits = screen(node, rules)
                counts[('descendant' if desc else 'source', 'checked')] += 1
                if hits:
                    print(row['id'], 'descendant' if desc else 'source', hits)
                    for name, val in hits.items():
                        counts[(name, val)] += 1
    print(dict(counts))


if __name__ == '__main__':
    main()
