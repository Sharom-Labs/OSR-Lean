#!/usr/bin/env python3
"""Check the literal released selector and reciprocal candidate at exact probes.

Local chart checks do not simulate Wolfram's dispatch after a downvalue fires.
"""
import csv
from fractions import Fraction as Q
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
from rubi_extension_match import add, at, eval_term, freeze, match, mul, power
from rubi_restated import term
from rubi_status.rule_lists import parse_full_form


def bindings(pattern, guards, body):
    return [e for e in match(pattern[1], body, {'x': 'x'}) if eval_term(guards, e) is True]


def hypergeometric_calls(t):
    if not isinstance(t, tuple):
        return []
    if at(t, 'Hypergeometric2F1'):
        return [t]
    return [gauss for subtree in t[1:] for gauss in hypergeometric_calls(subtree)]


def specialize(result, x):
    return eval_term(result, {
        'x': x,
        'Arg': lambda z: 0 if z >= 0 else 'Pi',
        'Abs': abs,
        'Unequal': lambda a, b: a != b,
        'Less': lambda a, b: a < b,
        'LessEqual': lambda a, b: a <= b,
        'Element': lambda a, domain: domain == 'Integers' and isinstance(a, (int, Q)) and a == int(a),
    })


with (ROOT / 'data/rubi-release-rules.tsv').open() as fd:
    release, = (r for r in csv.DictReader(fd, delimiter='\t')
                if '/1.1.2.2 (' in r['section'] and r['rule'] == '39')
release_pattern = freeze(parse_full_form(re.sub(r'\b([a-z])\.', r'\1_.', release['pattern'])))
release_guards = ('And', *freeze(parse_full_form(release['conditions']))[1:])
release_value = freeze(parse_full_form(release['result']))

text = Path(__file__).with_name('symbolic-work.md').read_text()
written, = re.findall(r'```mathematica\n(.*?)\n```', text, re.S)
candidate_pattern, candidate_value, candidate_guards = (freeze(term(s.strip())) for s in re.split(r':=|/;', written))

# The same held input matches the same released guard for both probes.
# No evaluation point is bound by the Int selector.
body = mul(power(mul(2, 'x'), Q(1, 2)), power(add(1, mul(-1, power('x', 2))), -1))
r, = bindings(release_pattern, release_guards, body)
s, = bindings(candidate_pattern, candidate_guards, body)
rhs = eval_term(release_value, r)
candidate = eval_term(candidate_value, s)
assert at(candidate, 'ConditionalExpression')
assert not at(rhs, 'ConditionalExpression')

for x, direct_z, reciprocal_z in ((Q(1, 2), Q(1, 4), Q(4)), (Q(3, 2), Q(9, 4), Q(4, 9))):
    direct, = hypergeometric_calls(specialize(rhs, x))
    _, reciprocal, condition = specialize(candidate, x)
    alternate, = hypergeometric_calls(reciprocal)
    assert direct == ('Hypergeometric2F1', 1, Q(3, 4), Q(7, 4), direct_z)
    assert alternate == ('Hypergeometric2F1', 1, Q(1, 4), Q(5, 4), reciprocal_z)
    assert eval_term(condition, {}) == (reciprocal_z < 1)
    assert (direct_z < 1) != (reciprocal_z < 1)

print('B5 release boundary: one held binding fires the same released rule on opposite local charts')
