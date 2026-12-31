#!/usr/bin/env python3
"""Check one explicit regular witness for each written logarithm rule."""
import csv
from fractions import Fraction

from check_formulas import D, I, check, counts, mp
from check_released_overlaps import shared
from rubi_extension_match import freeze


Q = {
    'AffineLogAtZero': ({'d': 2, 'e': 3}, 1),
    'AffineLogAtZeroDirectChart': ({'e': (8-4*I)/5}, 1+I/2),
    'AffinePowerLogParts': ({'h': 2, 'm': -2}, 1),
    'ArcsinhBasePositiveQuadratic': ({}, 1),
    'ArctanhBaseInward': ({'f': 4, 'g': -1, 'u': 4, 'v': -1}, 1),
    'ArctanhBaseOutward': ({}, 1),
    'ArctanhDirectChart': ({'g': -1, 'v': -1}, Fraction(3, 5)),
    'ArctanhReciprocalChart': ({}, Fraction(3, 4)),
    'CircularArcsinhPair': ({'g': -1, 'v': -1}, Fraction(1, 2)),
    'EulerBaseChartPlusPlus': ({}, 1+I/4),
    'EulerBaseChartMinusPlus': ({}, 1+I/4),
    'EulerBaseChartPlusMinus': ({}, 1+I/4),
    'EulerBaseChartMinusMinus': ({}, 1+I/4),
    'ExteriorArcsinhBase': ({'f': -1, 'u': -1}, 2),
    'ExteriorArctanhPair': ({'f': -1, 'u': -1}, 2),
    'FirstXOrder': ({'r': Fraction(-1, 2)}, 1),
    'FirstXOrderPole': ({}, 1),
    'Homogeneous': ({'m': 1, 'r': Fraction(-1, 2)}, 1),
    'HomogeneousLogSquare': ({'m': 0, 'r': Fraction(-1, 2)}, 1),
    'LowerQuadraticOrderEvenBase': ({'r': Fraction(1, 2)}, 1),
    'LowerQuadraticOrderReciprocalBase': ({'r': Fraction(1, 2)}, 1),
    'LowerXOrder': ({'m': 3, 'r': Fraction(-1, 2)}, 1),
    'RaiseQuadraticOrderAtXResonance': ({'m': 2, 'r': Fraction(-3, 2)}, 1),
    'RaiseQuadraticOrderEvenBase': ({'r': Fraction(-3, 2)}, 1),
    'RaiseQuadraticOrderReciprocalBase': ({'r': Fraction(-3, 2)}, 1),
    'RaiseXOrder': ({'m': -3, 'r': Fraction(-1, 2)}, 1),
    'SimplePoleAtRoot': ({'f': -1}, 2),
    'SimplePoleConjugateRoots': ({}, 2),
    'SimplePoleDoubleLogRoot': ({}, 2),
    'SimplePoleRealRoots': ({'f': -1, 'e': 2}, 2),
    'SimplePoleChartDDPlus': ({'f': -1, 'e': 2}, (2+I/8)),
    'SimplePoleChartDDMinus': ({'f': -1, 'e': -2}, (-2+I/8)),
    'SimplePoleChartDRPlus': ({'f': -1, 'e': 2}, (2+I/8)),
    'SimplePoleChartDRMinus': ({'f': -1, 'e': -2}, (-2+I/8)),
    'SimplePoleChartRDPlus': ({'f': -1, 'e': 2}, (2+I/8)),
    'SimplePoleChartRDMinus': ({'f': -1, 'e': -2}, (-2+I/8)),
    'SimplePoleChartRRPlus': ({'f': -1, 'e': 2}, (2+I/8)),
    'SimplePoleChartRRMinus': ({'f': -1, 'e': -2}, (-2+I/8)),
    'SimplePoleAtRootChartDPlus': ({'f': -1, 'e': 1}, 2+I/8),
    'SimplePoleAtRootChartDMinus': ({'f': -1, 'e': -1}, -2+I/8),
    'SimplePoleAtRootChartRPlus': ({'f': -1, 'e': 1}, 2+I/8),
    'SimplePoleAtRootChartRMinus': ({'f': -1, 'e': -1}, -2+I/8),
    'SplitReciprocalPole': ({}, 1),
}
E = {
    'CotLogExponentialBase': {'c': Fraction(1, 2)},
    'CotLogExponentialWeight': {'c': Fraction(1, 2)},
    'CotLogMonomialBase': {'a': I, 'c': Fraction(1, 2)},
    'CotLogMonomialWeight': {'a': I, 'c': Fraction(1, 2)},
    'CothLogComplementBoth': {'a': 3, 'c': 1},
    'CothLogComplementDenominator': {'a': 1, 'b': 2, 'c': 1},
    'CothLogExponentialBase': {'a': 3, 'c': -1},
    'CothLogExponentialWeight': {'a': 3, 'c': -1},
    'CothLogMonomialNumerator': {'a': 1, 'c': 1},
    'TanLogExponentialBase': {},
    'TanLogExponentialWeight': {},
    'TanLogMonomialBase': {'a': -I},
    'TanLogMonomialWeight': {'a': -I},
    'TanhLogExponentialBase': {},
    'TanhLogExponentialReflectedBase': {'a': 1, 'b': 2},
    'TanhLogExponentialReflectedWeight': {'a': 1, 'b': 2},
    'TanhLogExponentialWeight': {},
}
M = {
    'MobiusLogQuotient': {'a': 1, 'b': 1, 'c': 3, 'd': 2, 'e': 2, 'f': 1},
    'MobiusLogQuotientReciprocal': {'a': 3, 'b': 2, 'c': 1, 'd': 1, 'e': 2, 'f': 1},
    'MobiusLogQuotientStationary': {'a': 1, 'b': 1, 'c': 3, 'd': 3, 'e': 2, 'f': 2},
    'MobiusLogQuotientStationaryReciprocal': {'a': 3, 'b': 3, 'c': 1, 'd': 1, 'e': 2, 'f': 2},
}


def scale(value):
    return D(value.numerator)/value.denominator if isinstance(value, Fraction) else value


HEADS = {
    'Add': lambda *values: sum(values), 'Multiply': lambda *values: mp.fprod(values),
    'Power': lambda x, p: mp.power(x, p),
    'Sqrt': mp.sqrt, 'Log': mp.log, 'Exp': mp.exp, 'PolyLog': mp.polylog,
    'Asinh': mp.asinh, 'Atanh': mp.atanh,
    'Tan': mp.tan, 'Cot': mp.cot, 'Tanh': mp.tanh, 'Coth': mp.coth,
    'Arg': mp.arg, 'Abs': abs, 'Less': lambda a, b: a < b,
    'Unequal': lambda a, b: a != b,
    'Element': lambda a, domain: domain == 'Integers' and mp.isint(a),
    'EqQ': lambda a, b: a == b, 'NeQ': lambda a, b: a != b,
    'GtQ': lambda a, b: a > b, 'LtQ': lambda a, b: a < b, 'LeQ': lambda a, b: a <= b,
    'IntegerQ': lambda a: mp.isint(a),
    'IGtQ': lambda a, b: mp.isint(a) and a > b,
    'ILtQ': lambda a, b: mp.isint(a) and a < b,
}


def value(tree, env, x, anchor=None, real=False):
    if isinstance(tree, int):
        return D(tree)
    if isinstance(tree, str):
        name = tree.rstrip('_.')
        if name == 'Pi':
            return +mp.pi
        if name == 'Integers':
            return name
        parameter = x if name == 'x' else I if name == 'I' else env[name]
        return parameter(x) if callable(parameter) else parameter
    h, *args = tree
    if h == 'With':
        bindings, body = args
        local = {name: value(rhs, env, x, anchor, real) for _, name, rhs in bindings[1:]}
        return value(body, env | local, x, anchor, real)
    if h == 'Int':
        body, binder = args
        assert binder == 'x' and anchor is not None
        # Any differentiable local primitives may fill the holes. Use a
        # nonzero starting value and midpoint quadrature over the tiny
        # interval, with error of third order in the test displacement.
        return 1+(x-anchor)*value(body, env, (x+anchor)/2, real=real)
    if h == 'FreeQ':
        params, binder = args
        assert binder == 'x' and params[0] == 'List'
        return all(p in env and not callable(env[p]) and mp.isfinite(env[p]) for p in params[1:])
    if h == 'ConditionalExpression':
        body, domain = args
        assert value(domain, env, x), ('ConditionalExpression', x)
        return value(body, env, x, anchor, real)
    if h == 'Or':
        return any(value(t, env, x) for t in args)
    if h == 'And':
        return all(value(t, env, x) for t in args)
    values = [value(t, env, x, anchor, real) for t in args]
    if h in ('Log', 'Sqrt') or (h == 'Power' and not mp.isint(values[1])):
        assert mp.im(values[0]) != 0 or mp.re(values[0]) > 0, (h, values)
    if h == 'PolyLog':
        assert mp.im(values[1]) != 0 or mp.re(values[1]) < 1, (h, values)
    if h == 'Asinh':
        assert mp.re(values[0]) != 0 or abs(mp.im(values[0])) < 1, (h, values)
    if h == 'Atanh':
        assert mp.im(values[0]) != 0 or abs(mp.re(values[0])) < 1, (h, values)
    result = HEADS[h](*values)
    assert not real or mp.im(result) == 0, (h, values)
    return result



def check_alternative_guards(rules, defaults):
    cases = [
        ('ArctanhDirectChart', 'ArctanhReciprocalChart', {}, Fraction(3, 4)),
        ('ArctanhReciprocalChart', 'ArctanhDirectChart', {'g': -1, 'v': -1}, Fraction(3, 5)),
        ('SimplePoleChartDDPlus', 'SimplePoleChartRRPlus', {'f': -1, 'e': 2}, 2),
        ('SimplePoleChartDDMinus', 'SimplePoleChartRRMinus', {'f': -1, 'e': -2}, -2),
        ('SimplePoleAtRootChartDPlus', 'SimplePoleAtRootChartRPlus', {'f': -1}, 2),
        ('SimplePoleAtRootChartDMinus', 'SimplePoleAtRootChartRMinus', {'f': -1, 'e': -1}, -2),
    ]
    for rejected, accepted, coefficients, point in cases:
        env = {k: scale(v) for k, v in (defaults | coefficients).items()}
        x = scale(point)
        for name in (rejected, accepted):
            rule = rules['rubiExtension03_04'+name]
            assert value(freeze(rule.guards), env, x) is True
            assert mp.isfinite(value(freeze(rule.pattern[1]), env, x))
            if name == accepted:
                assert mp.isfinite(value(freeze(rule.result), env, x))
            else:
                try:
                    value(freeze(rule.result), env, x)
                except AssertionError as err:
                    assert err.args[0] == ('ConditionalExpression', x), (name, err)
                else:
                    raise AssertionError((name, x, 'the result guard should reject this point'))
    print(f'{len(cases)} regular sources with a rejected result chart and an accepted alternative')

def main():
    defaults = dict.fromkeys('a b c d e f g h k m p r u v'.split(), 1)
    params = {**{('04', name): (defaults | coefficients, x) for name, (coefficients, x) in Q.items()},
              **{('05', name): (defaults | {'a': 2, 'c': 0, 'm': 2} | coefficients, 0)
                 for name, coefficients in E.items()},
              **{('06', name): (defaults | coefficients, 0) for name, coefficients in M.items()}}
    with (shared.ROOT / 'data/rubi-extension.tsv').open() as stream:
        ledger = {r['id']: r for r in csv.DictReader(stream, delimiter='\t')}
    seen = set()
    rules = {rule.name: rule for rule in shared.read_rules()}
    for rule in rules.values():
        if not rule.name.startswith('rubiExtension03_'):
            continue
        suffix = rule.name.removeprefix('rubiExtension03_')
        section, name = suffix[:2], suffix[2:]
        coefficients, point = params[section, name]
        x0 = scale(point)
        env = {k: scale(v) for k, v in coefficients.items()}
        body, result, guards = map(freeze, (rule.pattern[1], rule.result, rule.guards))
        assert value(guards, env, x0) is True, (name, coefficients)
        for real in ((False, True) if ledger[rule.id]['lean_real'] else (False,)):
            def want(x):
                return value(body, env, x, real=real)

            def answer(x):
                return value(result, env, x, x0, real=real)

            assert mp.isfinite(want(x0)) and mp.isfinite(answer(x0)), name
            check(name, answer, want, x0, complex_direction=not real)
        seen.add((section, name))
    assert seen == params.keys()
    print(f'{len(seen)} written rules: regular witnesses and {sum(counts.values())} derivative comparisons '
          f'(mpmath {mp.__version__})')
    check_alternative_guards(rules, defaults)


if __name__ == '__main__':
    main()
