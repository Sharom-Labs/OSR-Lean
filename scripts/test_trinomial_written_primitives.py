"""Differentiate written trinomial primitives and selected receiving routes."""
from collections import Counter
import csv
from fractions import Fraction
from math import isqrt
import os
from pathlib import Path
import re
import unittest

import mpmath as mp
import sympy as sp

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


class TrinomialReleasePlacement(unittest.TestCase):
    def test_insertion_follows_every_constructive_rule_in_both_sections(self):
        with RELEASE.open(newline='') as file:
            rows = list(csv.DictReader(file, delimiter='\t'))
        for section, anchor, omissions in (('1.2.2.3', 113, {55, 56, 57, 58, 65}),
                                           ('1.2.2.4', 108, {1, 2})):
            with self.subTest(section=section):
                entries = {int(r['rule']): r for r in rows if f'/{section} ' in r['section']}
                self.assertEqual(set(entries), set(range(1, anchor + 2)) - omissions)
                refusals = [n for n, r in entries.items() if term(r['result'])[0] == 'Unintegrable']
                self.assertEqual(sorted(refusals), [anchor, anchor + 1])

    def test_released_factor_handoff_overlaps_the_signed_pole_normalization(self):
        # b != 0 keeps the release pattern's quadratic term visible.
        raw = '(1+2*x^2)^(1/2)*(9+3*x^2+16*x^4)^(-1/2)'
        radical = 'Sqrt[1+2*x^2]/Sqrt[9+3*x^2+16*x^4]'
        release = release_rule('1.2.2.3', 101)
        signed = next(r for r in read_rules() if r.id.endswith('03SignedSimplePoleReal'))
        for rule, source in ((release, radical), (signed, raw)):
            with self.subTest(rule=rule.id):
                subject = eval_term(freeze(term(source)), {})
                self.assertTrue(any(eval_term(freeze(rule.guards), bindings) is True
                                    for bindings in match(freeze(rule.pattern[1]), subject, {'x': 'x'})))
        self.assertEqual(release.result[0], 'With')
        self.assertIn('Int', repr(release.result))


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
        'Sqrt': mp.sqrt, 'Log': mp.log, 'Abs': abs, 'Atan': mp.atan, 'Atanh': mp.atanh,
        'Sin': mp.sin, 'Cos': mp.cos, 'EllipticF': mp.ellipf,
        'EllipticE': mp.ellipe, 'EllipticPi': mp.ellippi, 'AppellF1': mp.appellf1,
    }
    values = [numeric(a, env) for a in args]
    if head == 'Log' and env.get('_real_log'):
        return mp.log(abs(values[0]))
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

    def test_literal_weighted_reciprocal_cubic_preserves_the_source_differential(self):
        key = 'integration.rubiExtension01_02_02_04ReciprocalLiteralCubicReal'
        rule = next(r for r in read_rules() if r.id == key)
        cases = ((38350, -2, '1/2', '1/2'), (38355, 2, '3/2', '1/2'),
                 (38373, -2, '-3/2', '1/2'), (38403, -12, '-1/2', '3/2'))
        for problem, m, q, p in cases:
            with self.subTest(problem=problem), mp.workdps(60):
                source = eval_term(freeze(term(f'x^({m})*(1+x^2)^({q})*(1+x^4)^({p})')), {})
                trace = Counter()
                result = Downvalues([rule], trace).solve(source, self.fail)
                self.assertEqual(trace, {key: 1})
                [pull] = [a for a in result[1:] if isinstance(a, tuple) and a[0] == 'Subst']
                scale = ('Multiply', *(a for a in result[1:] if a != pull))
                _, (_, kernel, binder), _, value = pull
                self.assertEqual(binder, 'x')
                for x in map(mp.mpf, ('-1.5', '-0.4', '0.4', '1.5')):
                    u = numeric(value, {'x': x})
                    jacobian = mp.diff(lambda v: numeric(value, {'x': v}), x)
                    self.close(numeric(scale, {'x': x}) * numeric(kernel, {'x': u}) * jacobian,
                               numeric(source, {'x': x}))

    def test_literal_zero_intercept_reaches_released_arctangent(self):
        rules = {r.id: r for r in read_rules()}
        release = release_rule('1.1.2.1', 10)
        for section, domain, text in (
            ('03', 'Complex', '(-x^2)^(1/2)*(1+x^4)^(-1)'),
            ('04', 'Complex', 'x^2*(-x^2)^(-1/2)*(1+x^4)^(-1)'),
            ('03', 'Real', '(2*x^2)^(1/2)*(1+x^4)^(-1)'),
        ):
            with self.subTest(section=section, domain=domain), mp.workdps(60):
                key = f'integration.rubiExtension01_02_02_{section}ZeroInterceptLiteral{domain}'
                trace = Counter()
                source = eval_term(freeze(term(text)), {})
                solver = Downvalues([rules[key], release], trace, utilities={
                    'PosQ': lambda a: a > 0,
                    'Rt': lambda a, n: 1 if (a, n) == (1, 2) else ('Rt', a, n),
                })
                result = solver.solve(source, self.fail)
                [pull] = [a for a in result[1:] if isinstance(a, tuple) and a[0] == 'Subst']
                scale = [a for a in result[1:] if a != pull]
                _, (_, kernel, binder), _, value = pull
                primitive = ('Multiply', *scale, ('Subst', solver.solve(kernel, self.fail), binder, value))
                self.assertEqual(trace, {key: 1, release.id: 1})
                t = mp.mpc('0.1', '0.7') if domain == 'Complex' else mp.mpf('0.7')
                for x in (t, -t):
                    self.close(mp.diff(lambda v: numeric(primitive, {'x': v}), x), numeric(source, {'x': x}))

    def test_literal_degenerate_binomials_expose_the_quadratic_or_cubic(self):
        rules = {r.id: r for r in read_rules()}
        for suffix, source_text in (
            ('ZeroInterceptLiteralReal', 'x^(-2)*(2*x^2)^(1/2)*(1+x^4)^(1/2)'),
            ('ConstantBinomialLiteralReal', 'x^(-2)*2^(1/2)*(1+x^4)^(1/2)'),
        ):
            with self.subTest(rule=suffix), mp.workdps(60):
                key = 'integration.rubiExtension01_02_02_04' + suffix
                source = eval_term(freeze(term(source_text)), {})
                trace = Counter()
                result = Downvalues([rules[key]], trace).solve(source, self.fail)
                self.assertEqual(trace, {key: 1})
                [pull] = [a for a in result[1:] if isinstance(a, tuple) and a[0] == 'Subst']
                scale = ('Multiply', *(a for a in result[1:] if a != pull))
                _, (_, kernel, binder), _, value = pull
                self.assertEqual(binder, 'x')
                self.assertEqual(value, ('Power', 'x', 2))
                for x in map(mp.mpf, ('-2', '-0.4', '0.4', '2')):
                    self.close(numeric(scale, {'x': x}) * numeric(kernel, {'x': x*x}) * (2*x),
                               numeric(source, {'x': x}))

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

    def test_literal_work_37893_reaches_the_written_pole_terminals(self):
        key = 'integration.rubiExtension01_02_02_03SignedLiteralSimplePoleReal'
        rule = next(r for r in read_rules() if r.id == key)

        def rational_root(body):
            if isinstance(body, (int, Fraction)) and body >= 0:
                a, b = isqrt(body.numerator), isqrt(body.denominator)
                if Fraction(a*a, b*b) == body:
                    return Fraction(a, b)
            return ('Sqrt', body)

        def no_residual(body):
            self.fail(f'unresolved Legendre kernel: {body}')

        poles = [self.rules['Pole'+name] for name in ('MinusOne', 'PlusOne', 'Negative', 'Positive')]
        for e, name in ((-1, 'Negative'), (1, 'Positive')):
            with self.subTest(e=e), mp.workdps(60):
                source = eval_term(freeze(term('(1+e*x^2)^(1/2)*(9+16*x^4)^(-1/2)')), {'e': e})
                trace = Counter()
                utilities = {'Sqrt': rational_root, 'Abs': abs}
                result = Downvalues([rule], trace, utilities=utilities).solve(source, no_residual)
                [pull] = [a for a in result[1:] if isinstance(a, tuple) and a[0] == 'Subst']
                scale = [a for a in result[1:] if a != pull]
                _, (_, kernel, binder), _, value = pull
                self.assertEqual(binder, 'x')
                # Check the instantiated pattern exactly: the evaluator has
                # already collapsed -4*k to a single rational coefficient.
                k, s = Fraction(5+3*e, 10), Fraction(5*e, 3)
                bindings = {'k': k, 's': s, 'x': 'x', **utilities}
                blanks = bindings | {'k_.': k, 's_': s, 'x_': 'x'}
                matches = [r for r in poles
                           if eval_term(freeze(r.pattern[1]), blanks) == kernel
                           and eval_term(freeze(r.guards), bindings)]
                self.assertEqual([r.id for r in matches], [self.rules['Pole'+name].id])
                self.assertEqual(trace, {key: 1})
                primitive = eval_term(freeze(matches[0].result), bindings)
                pullback = ('Multiply', *scale, ('Subst', primitive, binder, value))
                for x in map(mp.mpf, ('-0.7', '-0.3', '0', '0.3', '0.7')):
                    self.close(mp.diff(lambda v: numeric(pullback, {'x': v}), x), numeric(source, {'x': x}))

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
    def test_exterior_work_reaches_the_weighted_appell_result(self):
        release = release_rule('1.1.2.4', 66)
        rules = {r.id: r for r in read_rules()}
        for problem, e, q in ((37708, 1, '1/2'), (37716, -1, '-3/2'),
                              (37717, -1, '-5/2'), (37718, -1, '-7/2'), (37719, -1, '-9/2')):
            with self.subTest(problem=problem), mp.workdps(60):
                suffix = 'PositiveExterior' if e > 0 else 'Exterior'
                key = 'integration.rubiExtension01_02_02_03SharedFactorLiteral' + suffix
                source = eval_term(freeze(term(f'(1+({e})*x^2)*(-1+x^4)^({q})')), {})
                trace = Counter()
                result = Downvalues([rules[key]], trace).solve(source, self.fail)
                [pull] = [a for a in result[1:] if isinstance(a, tuple) and a[0] == 'Subst']
                scale = [a for a in result[1:] if a != pull]
                _, (_, kernel, binder), _, coordinate = pull
                primitive = Downvalues([release], trace).solve(kernel, self.fail)
                self.assertEqual(trace, {key: 1, release.id: 1})
                result = ('Multiply', *scale, ('Subst', primitive, binder, coordinate))
                for x in map(mp.mpf, ('-3', '-1.25', '1.25', '3')):
                    got = mp.diff(lambda v: numeric(result, {'x': v}), x)
                    want = numeric(source, {'x': x})
                    self.assertLessEqual(abs(got-want), mp.mpf('1e-44') * max(1, abs(want)))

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


Z = sp.Symbol('x')


def rational_expression(tree):
    """Read only the exact rational residual language used in these replays."""
    if isinstance(tree, (int, Fraction)):
        return sp.Rational(tree.numerator, tree.denominator)
    if tree == 'x':
        return Z
    head, *args = tree
    values = map(rational_expression, args)
    return {'Add': sp.Add, 'Multiply': sp.Mul, 'Power': sp.Pow}[head](*values)


def rational_weight(body, binder):
    if binder != 'x':
        return False
    try:
        return bool(rational_expression(body).is_rational_function(Z))
    except (KeyError, TypeError, ValueError):
        return False


def rational_split(body):
    # In this replay, use exact partial fractions over Q for the rational
    # part of ExpandIntegrand. This does not model Rubi's choice to expand.
    source = rational_expression(body)
    split = sp.apart(source, Z)
    if sp.cancel(source - split) != 0:
        raise ValueError('partial fractions changed the residual')
    return split


def read_rational(expr):
    return eval_term(freeze(term(str(expr).replace('**', '^'))), {})


def center_euler_fractions(split):
    """Center the two translated quadratics; keep the third factor whole."""
    bases = {1: 2 - Z**2, -1: 2 - Z**2, 0: 1 + Z**2}
    centered = {offset: [] for offset in bases}
    for piece in sp.Add.make_args(split):
        num, den = sp.fraction(piece)
        unit, factors = sp.factor_list(den, Z)
        if not factors or factors[0][0] == Z:
            centered[0].extend(read_rational(coeff * Z**degree / den)
                               for (degree,), coeff in sp.Poly(num, Z).terms())
            continue
        [(factor, order)] = factors
        if sp.degree(factor, Z) == 1:
            offset = factor.subs(Z, 0)
            num = sp.Poly(num.subs(Z, Z-offset) / unit, Z)
            centered[offset].extend(read_rational(coeff * Z**(degree-order))
                                    for (degree,), coeff in num.terms())
            continue
        offset = {Z**2 + 2*Z - 1: 1, Z**2 - 2*Z - 1: -1, Z**2 + 1: 0}[factor]
        num = sp.Poly(num.subs(Z, Z-offset) * (-1 if offset else 1)**order / unit, Z)
        for (degree,), coeff in num.terms():
            centered[offset].append(read_rational(coeff * Z**degree / bases[offset]**order))
    return {offset: eval_term(('Add', *pieces), {}) for offset, pieces in centered.items() if pieces}


class ReleasedRationalTerminal(unittest.TestCase):
    def euler_terminals(self):
        rules = [release_rule(section, number) for section, number in (
            ('1.1.2.1', 9), ('1.1.2.2', 2), ('1.1.2.1', 10), ('1.1.2.1', 13),
            ('1.1.1.1', 16), ('1.1.1.1', 30), ('1.1.1.1', 15),
        )]
        trace = Counter()

        def no_residual(body):
            self.fail(f'unresolved Euler residual: {body}')

        def exact_root(a, n):
            self.assertEqual(n, 2)
            self.assertIn(a, (1, 2))
            return 1 if a == 1 else ('Sqrt', 2)

        solver = Downvalues(rules, trace, utilities={
            'PosQ': lambda a: a > 0, 'NegQ': lambda a: a < 0, 'Rt': exact_root,
        })
        return rules, trace, solver, no_residual

    def check_conic_work(self, q, expected_rules, weight=None):
        section = '03' if weight is None else '04'
        key = f'integration.rubiExtension01_02_02_{section}ConicLiteralFiniteReal'
        rule = next(r for r in read_rules() if r.id == key)
        monomial = '' if weight is None else f'x^({weight})*'
        source = eval_term(freeze(term(f'{monomial}(1+x^2)^({q})*(1-x^4)^(-2)')), {})
        trace = Counter()
        pullback = Downvalues([rule], trace, utilities={'Sqrt': lambda a: 1 if a == 1 else ('Sqrt', a)}).solve(source, self.fail)
        self.assertEqual(trace, {key: 1})
        _, (_, residual, binder), _, value = pullback
        self.assertEqual(binder, 'x')
        self.check_euler_primitive(source, residual, value, 1, expected_rules,
                                   include_center=weight is None or weight >= 0)

    def check_euler_primitive(self, source, residual, value, scale, expected_rules, include_center=True):
        split = rational_split(residual)
        centered = center_euler_fractions(split)
        rebuilt = sum(rational_expression(body).subs(Z, Z+offset) for offset, body in centered.items())
        self.assertEqual(sp.cancel(split - rebuilt), 0)

        rules, trace, solver, no_residual = self.euler_terminals()
        parts = {offset: solver.solve(body, no_residual) for offset, body in centered.items()}
        if expected_rules is not None:
            self.assertEqual(trace, {rules[i].id: count for i, count in expected_rules.items()})
        self.assertTrue(trace)

        def primitive(x):
            z = numeric(value, {'x': x})
            return numeric(scale, {'x': x}) * sum(numeric(part, {'x': z+offset, '_real_log': True})
                                                     for offset, part in parts.items())

        with mp.workdps(60):
            for x in map(mp.mpf, ('-0.8', '-0.3', '0', '0.3', '0.8')):
                if x == 0 and not include_center:
                    continue
                got, want = mp.diff(primitive, x), numeric(source, {'x': x})
                self.assertLessEqual(abs(got-want), mp.mpf('1e-44') * max(1, abs(want)))

    def test_work_38135_from_literal_factor_through_three_binomials(self):
        default_root = RELEASE.parents[1]
        receiver_root = Path(os.environ.get('RUBI_RECEIVER_ROOT', default_root)).resolve()
        if receiver_root == default_root and not (receiver_root / 'rubi-extension/1.1.2.5.m').exists():
            self.skipTest('receiving rules not in this checkout; set RUBI_RECEIVER_ROOT')
        receiver = next(r for r in read_rules(receiver_root) if r.id.endswith('02UnweightedQuadraticConic'))
        entry = next(r for r in read_rules() if r.id.endswith('03FactorIntegerReal'))
        source = eval_term(freeze(term('(1+x^2)^(-1/2)*(1-x^4)^(-2)')), {})
        trace = Counter()
        def exact_sqrt(arg):
            if isinstance(arg, tuple):
                return ('Sqrt', arg)
            self.assertIn(arg, (1, 4))
            return isqrt(int(arg))

        solver = Downvalues([entry, receiver], trace, utilities={
            'GeQ': lambda a, b: a >= b, 'Sqrt': exact_sqrt,
        })
        _, scale, (_, (_, expansion, inner), outer, value) = solver.solve(source, self.fail)
        self.assertEqual(trace, {entry.id: 1, receiver.id: 1})
        self.assertEqual((inner, outer), ('x', 'x'))
        head, residual, binder = expansion
        self.assertEqual((head, binder), ('ExpandIntegrand', 'x'))
        self.check_euler_primitive(source, residual, value, scale, {0: 4, 1: 1, 2: 1, 3: 1})

    def test_work_38135_from_literal_conic_to_released_real_terminals(self):
        self.check_conic_work('-1/2', {0: 4, 1: 1, 2: 1, 3: 1})

    def test_work_37791_from_literal_conic_to_released_terminals(self):
        self.check_conic_work('5/2', {0: 1, 1: 1, 3: 1})

    def test_work_38134_from_weighted_literal_conic_to_released_terminals(self):
        self.check_conic_work('-1/2', {0: 4, 1: 1, 2: 1, 3: 1}, weight=2)

    def test_finite_conic_work_reaches_released_terminals(self):
        for origin, q, lowest in ((38135, '-1/2', -4), (38143, '-3/2', -2)):
            for weight in range(lowest, 11, 2):
                with self.subTest(problem=origin-weight//2):
                    self.check_conic_work(q, None, weight=weight or None)

    def test_weighted_literal_conic_normalizes_the_weighted_work_orders(self):
        shapes = [(38135 - m//2, m, '-1/2') for m in range(-4, 11, 2) if m]
        shapes += [(38143 - m//2, m, '-3/2') for m in range(-2, 11, 2) if m]
        rules = {r.id: r for r in read_rules()}
        for suffix, d, e, x in (('FiniteReal', 1, 1, mp.mpf('0.5')),
                                ('InfinityReal', -1, 1, mp.mpf('2')),
                                ('InfinityComplex', 1, -1, mp.mpc('0.25', '0.125'))):
            key = 'integration.rubiExtension01_02_02_04ConicLiteral' + suffix
            for problem, m, q in shapes:
                with self.subTest(problem=problem, rule=suffix), mp.workdps(60):
                    source = eval_term(freeze(term(f'x^({m})*(d+e*x^2)^({q})*(2-x^4)^(-2)')), {'d': d, 'e': e})
                    trace = Counter()
                    _, (_, residual, _), _, value = Downvalues([rules[key]], trace).solve(source, self.fail)
                    self.assertEqual(trace, {key: 1})
                    z = numeric(value, {'x': x})
                    got = numeric(residual, {'x': z}) * mp.diff(lambda v: numeric(value, {'x': v}), x)
                    want = numeric(source, {'x': x})
                    self.assertLessEqual(abs(got-want), mp.mpf('1e-44') * max(1, abs(want)))

    def test_literal_infinity_conic_charts_keep_their_rational_residual(self):
        for suffix, d, e, point in (('Real', -1, 1, '2'), ('Complex', 1, -1, '0')):
            key = 'integration.rubiExtension01_02_02_03ConicLiteralInfinity' + suffix
            rule = next(r for r in read_rules() if r.id == key)
            source = eval_term(freeze(term('(d+e*x^2)^(5/2)*(2-x^4)^(-2)')), {'d': d, 'e': e})
            trace = Counter()
            _, (_, residual, _), _, value = Downvalues([rule], trace).solve(source, self.fail)
            self.assertEqual(trace, {key: 1})
            with mp.workdps(60):
                x = mp.mpf(point)
                z = numeric(value, {'x': x})
                got = numeric(residual, {'x': z}) * mp.diff(lambda v: numeric(value, {'x': v}), x)
                want = numeric(source, {'x': x})
                self.assertLessEqual(abs(got-want), mp.mpf('1e-44') * max(1, abs(want)))

    def test_general_quadratic_conic_reaches_released_arctangent(self):
        rules = {r.id: r for r in read_rules()}
        release = release_rule('1.1.2.1', 10)
        source = eval_term(freeze(term('x^(-1)*(-1+3*x+x^2)^(-1/2)')), {})
        for domain in ('Real', 'Complex'):
            with self.subTest(domain=domain), mp.workdps(60):
                key = 'integration.rubiExtension01_02_02_04LinearQuadraticConic' + domain
                trace = Counter()
                def root(arg, degree=2):
                    return 1 if (arg, degree) == (1, 2) else ('Sqrt', arg)

                solver = Downvalues([rules[key], release], trace,
                                    utilities={'Sqrt': root, 'Rt': root, 'PosQ': lambda a: a > 0,
                                               'RationalFunctionQ': rational_weight, 'GeQ': lambda a, b: a >= b})
                _, (_, kernel, binder), _, value = solver.solve(source, self.fail)
                self.assertEqual(binder, 'x')
                # Cancel the exact rational residual in the replay only.
                reduced = sp.cancel(rational_expression(kernel))
                self.assertEqual(reduced, 2/(1+Z**2))
                terminal = solver.solve(read_rational(reduced), self.fail)
                self.assertEqual(trace, {key: 1, release.id: 1})
                primitive = ('Subst', terminal, binder, value)
                point = mp.mpf(1) if domain == 'Real' else mp.mpc('1.1', '0.2')
                got = mp.diff(lambda v: numeric(primitive, {'x': v}), point)
                want = numeric(source, {'x': point})
                self.assertLessEqual(abs(got-want), mp.mpf('1e-44') * max(1, abs(want)))

    def test_general_quadratic_conic_with_a_nonmonomial_weight(self):
        rules = {r.id: r for r in read_rules()}
        for domain, c, point in (('Real', 1, '1.1'), ('Complex', -1, '0.2')):
            with self.subTest(domain=domain), mp.workdps(60):
                key = 'integration.rubiExtension01_02_02_04LinearQuadraticConic' + domain
                for weight in ('(1+2*x)/(3+x^2)', '1'):
                    source = eval_term(freeze(term(f'({weight})*(1+3*x+({c})*x^2)^(-1/2)')), {})
                    trace = Counter()
                    _, (_, kernel, binder), _, value = Downvalues([rules[key]], trace,
                        utilities={'RationalFunctionQ': rational_weight, 'GeQ': lambda a, b: a >= b}).solve(source, self.fail)
                    self.assertEqual((binder, trace), ('x', {key: 1}))
                    t = mp.mpf(point) if domain == 'Real' else mp.mpc(point, '0.1')
                    image = numeric(value, {'x': t})
                    got = numeric(kernel, {'x': image}) * mp.diff(lambda v: numeric(value, {'x': v}), t)
                    want = numeric(source, {'x': t})
                    self.assertLessEqual(abs(got-want), mp.mpf('1e-44') * max(1, abs(want)))

    def test_work_38659_specialization_reaches_released_elementary_results(self):
        # Match the released substitution before expanding the rational
        # residual. This does not install a new downvalue.
        source = freeze(term('(2+3*x^2)/(x^3*(1+x^4)^2)'))
        square = release_rule('1.2.2.4', 10)
        bindings = [env for env in match(freeze(square.pattern[1]), eval_term(source, {}), {'x': 'x'})
                    if eval_term(freeze(square.guards), env)]
        self.assertEqual(len(bindings), 1)
        pullback = eval_term(freeze(square.result), bindings[0])
        self.assertEqual(pullback, eval_term(freeze(term('Subst[Int[(2+3*x)/(x^2*(1+x^2)^2),x],x,x^2]/2')), {}))
        _, _, (_, (_, body, _), _, _) = pullback
        pieces = []
        for piece in sp.Add.make_args(rational_split(body)):
            num, den = sp.fraction(piece)
            pieces.extend(read_rational(coeff * Z**degree / den)
                          for (degree,), coeff in sp.Poly(num, Z).terms())
        fraction = eval_term(('Add', *pieces), {})
        self.assertEqual(sp.cancel(rational_expression(fraction) - rational_expression(body)), 0)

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
