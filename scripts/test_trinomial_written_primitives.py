"""Differentiate written trinomial primitives and selected receiving routes."""
from collections import Counter
import csv
from fractions import Fraction
from math import isqrt
from pathlib import Path
import re
import unittest

import mpmath as mp

from check_rubi_extension import WrittenRule, read_rules, term
from rubi_extension_match import Downvalues, eval_term, freeze, match

PREFIX = 'integration.rubiExtension01_02_02_04Cubic'
RELEASE = Path(__file__).resolve().parents[1] / 'data/rubi-release-rules.tsv'


def release_rule(section, number):
    with RELEASE.open(newline='') as file:
        row = next(r for r in csv.DictReader(file, delimiter='\t')
                   if f'/{section} ' in r['section'] and r['rule'] == str(number))
    lhs = re.sub(r'\b(\w+)\.', r'\1_.', row['pattern']).replace(', x_symbol]', ', x]')

    def without_unit_product(tree):
        if not isinstance(tree, list):
            return tree
        head, *args = tree
        args = [without_unit_product(a) for a in args]
        if head == 'Multiply':
            args = [a for a in args if a != 1]
            if len(args) == 1:
                return args[0]
        return [head, *args]

    return WrittenRule(f'release:{section}:{number}', RELEASE, without_unit_product(term(lhs)),
                       term(row['result']), ['And', *term(row['conditions'])[1:]])


def numeric(tree, env):
    if isinstance(tree, (int, Fraction)):
        return mp.mpf(tree.numerator) / tree.denominator
    if isinstance(tree, str):
        return env[tree.rstrip('_.')]
    head, *args = tree
    if head == 'With':
        bindings, body = args
        locals_ = {name: numeric(expr, env) for _, name, expr in bindings[1:]}
        return numeric(body, env | locals_)
    if head == 'Subst':
        body, binder, value = args
        return numeric(body, env | {binder: numeric(value, env)})
    operators = {
        'Add': mp.fsum, 'Multiply': mp.fprod, 'Power': mp.power,
        'Sqrt': mp.sqrt, 'Log': mp.log, 'Abs': abs, 'Atan': mp.atan,
        'Sin': mp.sin, 'Cos': mp.cos, 'EllipticF': mp.ellipf,
        'EllipticE': mp.ellipe, 'EllipticPi': mp.ellippi, 'AppellF1': mp.appellf1,
    }
    values = [numeric(a, env) for a in args]
    if head in ('Add', 'Multiply'):
        return operators[head](values)
    return operators[head](*values)


class CubicTerminals(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = {r.id.removeprefix(PREFIX): r for r in read_rules() if r.id.startswith(PREFIX)}

    def value(self, name, x, **bindings):
        return numeric(freeze(self.rules[name].result), bindings | {'x': x})

    def close(self, got, want):
        self.assertLessEqual(abs(got - want), mp.mpf('1e-44') * max(1, abs(want)))

    def test_written_pole_guards_and_results(self):
        pole_names = ['PoleMinusOne', 'PolePlusOne', 'PoleNegative', 'PolePositive']
        with mp.workdps(60):
            for name, k, s in (
                ('PoleMinusOne', Fraction(1, 2), -1), ('PolePlusOne', Fraction(1, 2), 1),
                ('PoleNegative', Fraction(1, 2), -2), ('PoleNegative', Fraction(-1, 16), -2),
                ('PolePositive', Fraction(1, 2), 2),
            ):
                with self.subTest(k=k, s=s):
                    env = {'k': k, 's': s, 'x': 'x'}
                    self.assertEqual([n for n in pole_names if eval_term(freeze(self.rules[n].guards), env)], [name])
                    xs = [mp.mpf(0), mp.mpf('-0.35'), mp.mpf('2')]
                    if s == 2:
                        xs.append(1 / mp.sqrt(2))  # The reflected point is not a pole.
                    for x in xs:
                        bindings = {'k': mp.mpf(k.numerator) / k.denominator, 's': mp.mpf(s)}
                        source = self.rules[name].pattern[1]
                        self.close(mp.diff(lambda y: self.value(name, y, **bindings), x),
                                   numeric(freeze(source), bindings | {'x': x}))

    def test_unsplit_work_38349_uses_the_written_moments_and_positive_pole(self):
        with mp.workdps(60):
            # The specialization has T(t)=1+t². The Hermite decomposition
            # at u=0 is independently checked by the Lean worked example.
            q = -1 / mp.sqrt(2)
            g = mp.sqrt(2 * (-q)**3)
            k, s = (1-q)/2, -1/q

            def primitive(x):
                u = 1/(1+x*x)
                w = x * mp.sqrt(u/(-q))
                W = u*u*x*mp.sqrt((1+x*x)*(1+x**4))
                return (W*(1/(4*u*u)+1/(8*u)) + q/g*(-self.value('First', w, k=k)/8
                        + q*self.value('Second', w, k=k)/8
                        - 3*self.value('PolePositive', w, k=k, s=s)/(16*q)))

            for x in map(mp.mpf, ('-2', '-0.5', '0', '0.5', '2')):
                self.close(mp.diff(primitive, x), mp.sqrt((1+x*x)*(1+x**4)))

    def test_unsplit_work_37902_keeps_the_quadratic_branch_whole(self):
        with mp.workdps(60):
            q = -1 / mp.sqrt(2)
            g = mp.sqrt(2 * (-q)**3)
            k = (1-q)/2

            def primitive(x):
                u = 1/(1+x*x)
                w = x * mp.sqrt(u/(-q))
                W = u*u*x*mp.sqrt((1+x*x)*(1+x**4))
                Q = (u-mp.mpf('0.5'))**2 + mp.mpf('0.25')
                return W*u/(4*Q) + q/(4*g)*(-self.value('First', w, k=k)
                                            + q*self.value('Second', w, k=k))

            for x in map(mp.mpf, ('-2', '-0.5', '0', '0.5', '2')):
                self.close(mp.diff(primitive, x), 1/(mp.sqrt(1+x*x)*(1+x**4)**mp.mpf('1.5')))


class SharedFactorHandoff(unittest.TestCase):
    def test_bounded_work_37450_reaches_the_released_appell_result(self):
        release = release_rule('1.1.2.3', 58)
        source = freeze(term('(1-x^2)*(1-x^4)^(-3/2)'))
        body = eval_term(source, {})

        def no_residual(residual):
            self.fail(f'unresolved integral: {residual}')

        with mp.workdps(60):
            for name, points in (
                ('SharedFactorPositiveEvenReal', (0, mp.mpf('0.4'), mp.mpf('-0.7'))),
                ('SharedBiquadraticFactorComplex', (0, mp.mpc('0.3', '0.2'), mp.mpc('-0.3', '0.2'))),
            ):
                key = 'integration.rubiExtension01_02_02_03' + name
                entry = next(r for r in read_rules() if r.id == key)
                trace = Counter()
                primitive = Downvalues([release, entry], trace, utilities={'GeQ': lambda a, b: a >= b}).solve(
                    body, no_residual)
                self.assertEqual(trace, {key: 1, release.id: 1})
                for x in points:
                    with self.subTest(rule=name, x=x):
                        want = numeric(source, {'x': x})
                        got = mp.diff(lambda y: numeric(primitive, {'x': y}), x)
                        self.assertLessEqual(abs(got-want), mp.mpf('1e-44') * max(1, abs(want)))


class ReleasedRationalTerminal(unittest.TestCase):
    def test_work_38659_specialization_reaches_released_elementary_results(self):
        # Match the released substitution before supplying a partial-fraction
        # certificate for the resulting rational integral. No new downvalue.
        source = freeze(term('(2+3*x^2)/(x^3*(1+x^4)^2)'))
        square = release_rule('1.2.2.4', 10)
        bindings = [env for env in match(freeze(square.pattern[1]), eval_term(source, {}), {'x': 'x'})
                    if eval_term(freeze(square.guards), env)]
        self.assertEqual(len(bindings), 1)
        pullback = eval_term(freeze(square.result), bindings[0])
        self.assertEqual(pullback, eval_term(freeze(term('Subst[Int[(2+3*x)/(x^2*(1+x^2)^2),x],x,x^2]/2')), {}))
        fraction = freeze(term('2/x^2+3/x-2/(1+x^2)-3*x/(1+x^2)-2/(1+x^2)^2-3*x/(1+x^2)^2'))
        # Clearing x²(1+x²)² leaves degree at most five. Six distinct
        # regular rational evaluations certify the supplied split exactly.
        for x in map(Fraction, (-3, -2, -1, 1, 2, 3)):
            self.assertEqual(eval_term(fraction, {'x': x}), (2+3*x)/(x*x*(1+x*x)**2))

        rules = [release_rule(section, number) for section, number in (
            ('1.1.2.1', 9), ('1.1.2.1', 10), ('1.1.2.2', 1), ('1.1.2.2', 2),
            ('1.1.1.1', 15), ('1.1.1.1', 16),
        )]
        trace = Counter()

        def no_residual(residual):
            self.fail(f'unresolved integral: {residual}')

        def remove_content(body, x):
            self.assertEqual(body, eval_term(freeze(term('1+x^2')), {}))
            self.assertEqual(x, 'x')
            return body

        def exact_root(a, order):
            self.assertEqual((a, order), (1, 2))
            return isqrt(int(a))

        result = Downvalues(rules, trace, utilities={
            'PosQ': lambda n: n > 0, 'Rt': exact_root, 'RemoveContent': remove_content,
        }).solve(eval_term(fraction, {}), no_residual)
        self.assertEqual(trace, {r.id: 1 for r in rules})
        _, scale, (_, _, binder, value) = pullback
        primitive = ('Multiply', scale, ('Subst', result, binder, value))
        with mp.workdps(60):
            for x in map(mp.mpf, ('-2', '-0.5', '0.5', '2')):
                got = mp.diff(lambda v: numeric(primitive, {'x': v}), x)
                want = numeric(source, {'x': x})
                self.assertLessEqual(abs(got-want), mp.mpf('1e-44') * max(1, abs(want)))


if __name__ == '__main__':
    unittest.main()
