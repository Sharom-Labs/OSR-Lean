#!/usr/bin/env python3
"""Read the Rubi rule with the existing translator and compare its Lean data.

The Lean reader below accepts only the small constructor/abbreviation fragment
used in this rule, and fails closed on unrecognized input. The comparison
allows reassociation and commutation of add/multiply and the expansion of
subtraction. It does not cancel factors, combine powers, or assume positivity.
"""
import re
import sys
from pathlib import Path

import sympy as sp
from sympy.parsing.mathematica import MathematicaParser

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
from rubi_state.lean_terms import ff
from rubi_state.rule_translation import translate


def fullform(parser, s):
    tokens = parser._from_mathematica_to_tokens(' '.join(s.split()))
    tree = parser._from_tokens_to_fullformlist(tokens)

    def normalize(t):
        if not isinstance(t, list):
            return t
        return [{'Times': 'Multiply', 'Plus': 'Add', 'ArcSin': 'Asin'}.get(t[0], t[0]),
                *map(normalize, t[1:])]
    return normalize(tree)


def rubi(s):
    names = {}

    def wildcard(m):
        alias = 'PatternVar' + m[1]
        names[alias] = m[1] + ('.' if m[2] == '.' else '_symbol' if m[2] == 'Symbol' else '_')
        return alias

    s = re.sub(r'([A-Za-z]+)_(\.|Symbol)?', wildcard, s)
    parser = MathematicaParser()
    lhs, result, guard = (fullform(parser, part) for part in re.split(r':=|/;', s))

    def restore(t):
        return list(map(restore, t)) if isinstance(t, list) else names.get(t, t)

    assert guard[0] == 'And'
    return translate(ff(restore(lhs)), ff(['List', *guard[1:]]), ff(result),
                     v2=True, nonzero=True, numerical_checks=True)


def lean(name):
    path = f'OSR/RubiExtension/Chapter01/Section01_01_02/{name}.lean'
    contents = (ROOT / path).read_text()
    aliases = {}

    def atom(toks, env):
        head = next(toks)
        if head == '(':
            val = atom(toks, env)
            assert next(toks) == ')'
            return val
        if head in ('v', 'Expr.var'):
            return 'var', next(toks).strip('"')
        if head in ('i', 'Expr.int'):
            return 'int', atom(toks, env)
        if head in ('add', 'sub', 'mul'):
            return 'app2', head, atom(toks, env), atom(toks, env)
        if head == 'Expr.app1':
            return 'app1', next(toks)[1:], atom(toks, env)
        if head == 'ellipticPi':
            return 'head', 'rubi1#EllipticPi', tuple(atom(toks, env) for _ in range(3))
        if head in ('ellipticF', 'ellipticE'):
            return 'head', 'rubi1#' + head[0].upper() + head[1:], (atom(toks, env), atom(toks, env))
        if head == 'Expr.app2':
            return 'app2', next(toks)[1:], atom(toks, env), atom(toks, env)
        if head == 'pwr':
            return 'pow', atom(toks, env), atom(toks, env)
        if head == '.int':
            return 'int', atom(toks, env)
        if head in ('.gt', '.ne', '.eq', '.ge', '.or'):
            return head[1:], atom(toks, env), atom(toks, env)
        if re.fullmatch(r'-?\d+', head):
            return int(head)
        if head in env:
            return env[head]
        params, body = aliases[head]
        return read(body, dict(zip(params, (atom(toks, env) for _ in params))))

    def read(s, env=None):
        toks = iter(re.findall(r'"[^"]*"|[^\s()]+|[()]', s))
        result = atom(toks, env or {})
        assert next(toks, None) is None
        return result

    for name, args, expr in re.findall(r'^abbrev (\w+)([^\n]*?) :=[ \t]*(?:\n[ \t]+)?(.*?)(?=\nabbrev|\n\n)',
                                       contents, re.M | re.S):
        params = re.search(r'\((.*?) : Expr\)', args)
        aliases[name] = (params[1].split() if params else [], expr)
    src = contents.split(' : CalculusRule where\n', 1)[1].split('\n\n', 1)[0]
    fields = dict(re.findall(r'^  (\w+) := (.*)$', src, re.M))
    conds = aliases[fields['conditions']][1].strip()
    assert conds.startswith('[') and conds.endswith(']')
    integrals = re.findall(r'\("(\w+)", (\w+)\)', fields.get('integrals', ''))
    assert (not integrals) == (fields['shape'] == '.antideriv')
    substs = re.findall(r'\("(\w+)", (\w+)\)', fields.get('substs', ''))
    return dict(x=fields['x'].strip('"'), body=read(fields['body']), result=read(fields['result']),
                substs=[(h, read(e)) for h, e in substs], integrals=[(h, read(e)) for h, e in integrals], conditions=list(map(read, conds[1:-1].split(','))),
                independent=re.findall(r'"(\w+)"', fields['independent']))


def canonical(tree):
    if isinstance(tree, list) or isinstance(tree, tuple) and (not tree or isinstance(tree[0], tuple)):
        return tuple(map(canonical, tree))

    if tree[0] != 'app2':
        return tuple(canonical(t) if isinstance(t, (tuple, list)) else t for t in tree)
    _, op, lhs, rhs = tree
    if op == 'root':
        return 'app2', op, canonical(lhs), canonical(rhs)
    if op == 'sub':
        return canonical(('app2', 'add', lhs, ('app2', 'mul', ('int', -1), rhs)))
    args = []
    for item in (canonical(lhs), canonical(rhs)):
        args.extend(item[2:] if item[:2] == ('app2', op) else [item])
    neutral = ('int', 1 if op == 'mul' else 0)
    args = [arg for arg in args if arg != neutral]
    if len(args) < 2:
        return args[0] if args else neutral
    return 'app2', op, *sorted(args)


sections = {
    '1.1.2.5': ('CollectUnweightedBinomialPole', 'TwoBinomialFinitePole', 'SplitThreeBinomialSecondKind', 'UnweightedQuadraticConic', 'UnweightedQuadraticConicSlope', 'LowerUnweightedBinomialOrder', 'RaiseUnweightedQuadraticPole'),
    '1.1.2.6': ('CollectWeightedBinomialPole', 'RaiseWeightAtBinomialPole', 'LowerWeightAtBinomialPole', 'RaiseQuadraticPole', 'RaiseMonomialPole', 'QuadraticConic', 'ThreeBinomialFirstKind', 'ThreeBinomialSecondKind', 'ThreeBinomialInfinityPole', 'RaiseWeightedQuadraticPole', 'WeightedMonomial', 'SplitWeightedQuadraticPoles', 'SplitWeightedTwoQuadraticPoles', 'SplitWeightedQuadraticNumerator', 'QuadraticConicSlope', 'LowerWeightedBinomialOrder', 'LowerMonomialDegree', 'ThreeBinomialFourthMoment'),
}


def written_rules():
    for section, names in sections.items():
        written = (ROOT / f'rubi-extension/{section}.m').read_text()
        written = re.sub(r'\(\*.*?\*\)', '', written, flags=re.S).strip()
        yield from zip(names, re.split(r'\n\s*\n(?=Int\[)', written), strict=True)


def term(tree, bindings):
    head, *args = tree
    if head == 'int':
        return sp.Integer(args[0])
    if head == 'var':
        return bindings[args[0]]
    if head == 'pow':
        return term(args[0], bindings)**term(args[1], bindings)
    if head == 'app2':
        op, l, r = args
        u, v = term(l, bindings), term(r, bindings)
        if op == 'root':
            return sp.root(u, v)
        if op == 'add':
            return u+v
        if op == 'sub':
            return u-v
        if op == 'mul':
            return u*v
    raise ValueError(tree)



if __name__ == '__main__':
    for name, chunk in written_rules():
        a, b = rubi(chunk), lean(name)
        assert a['x'] == b['x']
        assert set(a['independent']) == set(b['independent'])
        assert [(h, canonical(e)) for h, e in a['substs']] == [(h, canonical(e)) for h, e in b['substs']]
        # Optional patterns and the nonzero exponent implicit in x^m may
        # narrow literal matching, not the algebraic interpretation.
        syntax = {('ne', ('var', v), ('int', 0)) for head, v, value in a['pattern_conditions']
                  if head == 'NeQ' and value == 0}
        optional_or_ordered = {'m'} | set(a['optional']) | {c[2][1] for c in b['conditions']
                                                  if c[:2] in (('gt', ('int', -1)), ('gt', ('int', 0)))}
        assert syntax <= {('ne', ('var', v), ('int', 0)) for v in optional_or_ordered}, (syntax, optional_or_ordered)
        assert [canonical(c) for c in a['conditions'] if c not in syntax] == [canonical(c) for c in b['conditions']], (name, a['conditions'], b['conditions'])
        for k in ('body', 'result'):
            assert canonical(a[k]) == canonical(b[k]), (name, k, canonical(a[k]), canonical(b[k]))
        assert [(h, canonical(e)) for h, e in a['integrals']] == [(h, canonical(e)) for h, e in b['integrals']]
        print(f'{name}: Rubi pattern, conditions, output and residual agree with Lean')
