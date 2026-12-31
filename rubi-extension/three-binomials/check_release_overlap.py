#!/usr/bin/env python3
"""Check a release overlap, a signed-chart gap, and the insertion anchors.

The literal pattern and guard checks do not model Rubi downvalue order.
"""
import csv
from fractions import Fraction
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
from check_rubi_extension import read_rules
from rubi_extension_match import eval_term, freeze, match
from rubi_status.rule_lists import parse_full_form

with (ROOT / 'data/rubi-release-rules.tsv').open() as table:
    rows = list(csv.DictReader(table, delimiter='\t'))


def section(number):
    return sorted((r for r in rows if f'/1.1.2.{number} (' in r['section']),
                  key=lambda r: int(r['rule']))


for number, last in ((5, 40), (6, 20)):
    release = section(number)
    expected = set(range(1, last + 1)) - ({20} if number == 5 else set())
    assert {int(r["rule"]) for r in release} == expected
    assert len(release) == len(expected)
    refusal = release[-1]
    assert parse_full_form(refusal['result'])[0] == 'Unintegrable'
    assert [h[0] for h in parse_full_form(refusal['conditions'])[1:]] == ['FreeQ']
    assert all(parse_full_form(r['result'])[0] != 'Unintegrable' for r in release[:-1])


# Literal mixed-sign overlap: 1/((1+x²)√(1−x²)√(1+2x²)).
# Keep the scalar 1 and the grouped reciprocal as written in both rules.
x2 = ('Power', 'x', 2)
subject = ('Multiply', 1, ('Power', ('Multiply', ('Add', 1, x2),
           ('Sqrt', ('Add', 1, ('Multiply', -1, x2))),
           ('Sqrt', ('Add', 1, ('Multiply', 2, x2)))), -1))


def numeric_comparisons(t):
    # This witness uses exact rational arguments in every comparison.
    if not isinstance(t, tuple):
        return t
    head, *args = t
    args = tuple(map(numeric_comparisons, args))
    if head in ('GeQ', 'LeQ'):
        return ('Not', ('LtQ' if head == 'GeQ' else 'GtQ', *args))
    return (head, *args)


def applicable(pattern, guards, integrand=subject):
    return any(eval_term(numeric_comparisons(guards), e) is True
               for e in match(pattern, integrand, {'x': 'x'}))


released_pi = section(5)[16]
# The release table spells an optional blank `b.` rather than `b_.`.
pattern = freeze(parse_full_form(re.sub(r'\b([a-z])\.', r'\1_.', released_pi['pattern'])))[1]
guards = ('And', *freeze(parse_full_form(released_pi['conditions']))[1:])
assert 'EllipticPi' in released_pi['result']

assert applicable(pattern, guards)
new_pi = next(r for r in read_rules() if r.id.endswith('TwoBinomialFinitePole'))
assert applicable(freeze(new_pi.pattern[1]), freeze(new_pi.guards))
print('Release overlap: §1.1.2.5 #17 and TwoBinomialFinitePole both match; '
      'terminal insertion anchors are #40 and §1.1.2.6 #20')

# The moment of the radical kernel of work 12791. Its two negative
# intercepts rule out the positive-intercept terminal under any permutation.
exterior_subject = ('Multiply', x2, ('Power', ('Multiply',
    ('Sqrt', ('Add', 9, ('Multiply', -1, x2))),
    ('Sqrt', ('Add', -1, x2)),
    ('Sqrt', ('Add', -4, x2))), -1))
rules = list(read_rules())
exterior = next(r for r in rules if r.id.endswith('ThreeBinomialExteriorPole'))
interior = next(r for r in rules if r.id.endswith('ThreeBinomialInfinityPole'))
assert applicable(freeze(exterior.pattern[1]), freeze(exterior.guards), exterior_subject)
assert not applicable(freeze(interior.pattern[1]), freeze(interior.guards), exterior_subject)
print('Work 12791 second moment: exterior matches; positive-intercept terminal does not')

ordered_subject = ('Multiply', x2, ('Power', ('Multiply',
    ('Sqrt', ('Add', -2, x2)),
    ('Sqrt', ('Add', -1, x2)),
    ('Sqrt', ('Add', -4, x2))), -1))
ordered = next(r for r in rules if r.id.endswith('ThreeBinomialOrderedPole'))
assert applicable(freeze(ordered.pattern[1]), freeze(ordered.guards), ordered_subject)
assert not applicable(freeze(exterior.pattern[1]), freeze(exterior.guards), ordered_subject)
assert not applicable(freeze(interior.pattern[1]), freeze(interior.guards), ordered_subject)
print('Three negative intercepts: ordered terminal matches; the positive-intercept charts do not')

# The first-kind kernel matches the new §6 terminal but also has an
# unconditional released substitution in §5. Do not infer that the new
# terminal runs when dispatcher order gives the §5 substitution precedence.
first_subject = ('Multiply', 1, ordered_subject[2])
first = next(r for r in rules if r.id.endswith('ThreeBinomialOrderedFirstKind'))
positive_first = next(r for r in rules if r.id.endswith('ThreeBinomialFirstKind'))
assert applicable(freeze(first.pattern[1]), freeze(first.guards), first_subject)
assert not applicable(freeze(positive_first.pattern[1]), freeze(positive_first.guards), first_subject)
released_first = next(r for r in section(5) if int(r['rule']) == 33)
released_pattern = freeze(parse_full_form(re.sub(r'\b([a-z])\.', r'\1_.', released_first['pattern'])))[1]
released_guards = ('And', *freeze(parse_full_form(released_first['conditions']))[1:])
assert applicable(released_pattern, released_guards, first_subject)
print('Ordered first-kind kernel: §6 fallback and released §5 #33 both match')

# Both extension matches are present; the terminal belongs before the
# general raising step in the written §6 fallbacks.
second = next(r for r in rules if r.id.endswith('ThreeBinomialOrderedSecondKind'))
raise_pole = next(r for r in rules if r.id.endswith('01_02RaiseQuadraticPole'))
negative_half = ('Multiply', ('Multiply', -1, 1), ('Power', 2, -1))
negative_three_halves = ('Multiply', ('Multiply', -1, 3), ('Power', 2, -1))
second_subject = ('Multiply', x2,
                  ('Power', ('Add', -2, x2), negative_three_halves),
                  ('Power', ('Add', -1, x2), negative_half),
                  ('Power', ('Add', -4, x2), negative_half))
assert applicable(freeze(second.pattern[1]), freeze(second.guards), second_subject)
numeric_subject = (*second_subject[:2],
                   *(('Power', base, Fraction(-3 if exp == negative_three_halves else -1, 2))
                     for _, base, exp in second_subject[2:]))
assert applicable(freeze(raise_pole.pattern[1]), freeze(raise_pole.guards), numeric_subject)
assert rules.index(second) < rules.index(raise_pole)
print('Ordered second-kind kernel: both §6 fallbacks match, terminal written first')

# The ordered quartic terminal is a fallback ahead of the more general
# quartic recurrence, which otherwise creates a different E residual.
fourth_subject = ('Multiply', ('Power', 'x', 4),
                  *(('Power', ('Add', a, x2), negative_half) for a in (-2, -1, -4)))
fourth = next(r for r in rules if r.id.endswith('ThreeBinomialOrderedFourthMoment'))
general_fourth = next(r for r in rules if r.id.endswith('02ThreeBinomialFourthMoment'))
assert applicable(freeze(fourth.pattern[1]), freeze(fourth.guards), fourth_subject)
assert applicable(freeze(general_fourth.pattern[1]), freeze(general_fourth.guards), fourth_subject)
assert rules.index(fourth) < rules.index(general_fourth)
print('Ordered quartic kernel: both §6 fallbacks match, terminal written first')

# The ordered simple branch pole matches the existing split into an F
# residual and a V/W residual. Only the new terminal closes this binding
# in the exterior chart without needing the latter residual.
branch_subject = ('Multiply', ('Power', ('Add', -2, x2), negative_three_halves),
                  ('Power', ('Add', -1, x2), negative_half),
                  ('Power', ('Add', -4, x2), negative_half))
branch = next(r for r in rules if r.id.endswith('ThreeBinomialOrderedBranchPole'))
split_branch = next(r for r in rules if r.id.endswith('SplitThreeBinomialSecondKind'))
assert applicable(freeze(branch.pattern[1]), freeze(branch.guards), branch_subject)
assert applicable(freeze(split_branch.pattern[1]), freeze(split_branch.guards), branch_subject)
assert rules.index(branch) < rules.index(split_branch)
print('Ordered unweighted branch pole: both §5 fallbacks match, terminal written first')
