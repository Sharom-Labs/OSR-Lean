"""Union, branch, parameter-role, and missing-evaluator regressions."""
import unittest

import mpmath as mp

from check_rule_coverage import case, union
from range_sampling import Sample, local
from range_statements import Unsupported
from range_values import NoValue, value
from rule_coverage_printed import replay
from rule_coverage_terms import Compiled, term


def omv(n):
    return dict(kind='OMV', name=n)


def omi(n):
    return dict(kind='OMI', integer=n)


def app(cd, name, *args):
    return dict(kind='OMA', applicant=dict(kind='OMS', cd=cd, name=name), arguments=args)


def fn(x, body):
    return dict(kind='OMBIND', binder=dict(kind='OMS', cd='fns1', name='lambda'),
                variables=[omv(x)], object=body)


def rule(conds, x='x', p='p', dom=('real','complex'), integer=()):
    body = app('arith1', 'power', omv(x), omv(p))
    integral = app('calculus1', 'int', fn(x, body))
    return dict(pattern=integral, replacement=fn(x, integral), conditions=conds, full=dom, integer=integer)


class Tests(unittest.TestCase):
    def test_union_with_reordered_parameter_names(self):
        pos = Compiled(rule([app('relation1', 'gt', omv('n'), omi(0))], 't', 'n'))
        neg = Compiled(rule([app('relation1', 'gt', omi(0), omv('p'))]))
        g = [('positive', pos), ('negative', neg)]
        origin = ('x', ('pow', ('var', 'x'), ('var', 'p')))
        for p, expected in [(1, ('covered', 'positive')), (-1, ('covered', 'negative')),
                            (0, ('outside', ['positive', 'negative']))]:
            with self.subTest(p=p):
                self.assertEqual(union(g, origin, {None: frozenset({'p'}), 'p': mp.mpf(p)}, {}, True, mp.mpf(2)), expected)

    def test_cut_and_integer_route(self):
        cut = app('osr1', 'off_cut_complex', fn('x', omv('x')))
        zset = dict(kind='OMS', cd='setname1', name='Z')
        pz = app('set1', 'in', omv('p'), zset)
        c = Compiled(rule([app('logic1', 'or', pz, cut)]))
        for point, p, outcome in [(-1, 1, True), (-1, mp.mpf('0.5'), False), (1, mp.mpf('0.5'), True)]:
            self.assertEqual(c.covers(c.pat, {None: frozenset({'p'}), 'p': p}, {}, False, mp.mpf(point)), outcome)

    def test_partial_coverage_is_not_a_gap(self):
        missing = Compiled(rule([app('rubi1', 'UnknownPredicate', fn('x', omv('x')))]))
        no = Compiled(rule([app('relation1', 'eq', omi(1), omi(0))]))
        yes = Compiled(rule([]))
        env = {None: frozenset({'p'}), 'p': 1}
        self.assertEqual(union([('missing', missing), ('excluded', no)], missing.pat, env, {}, True, mp.mpf(1))[0], 'unknown')
        self.assertEqual(union([('missing', missing), ('covered', yes)], missing.pat, env, {}, True, mp.mpf(1)), ('covered', 'covered'))

    def test_integer_only_proof_does_not_cover_fractional_exponents(self):
        c = Compiled(rule([], dom=(), integer=('real',)))
        for p, covered in [(1, True), (mp.mpf('0.5'), False)]:
            self.assertEqual(c.covers(c.pat, {None: frozenset({'p'}), 'p': p}, {}, True, mp.mpf(2)), covered)

    def test_unsupported_guard_cannot_hide_definite_exclusion(self):
        g = Compiled(rule([app('rubi1', 'UnknownPredicate', fn('x', omv('x'))), app('relation1', 'eq', omi(1), omi(0))]))
        self.assertFalse(g.covers(g.pat, {None: frozenset({'p'}), 'p': 1}, {}, True, mp.mpf(2)))

    def test_exported_derivative_is_applied_at_the_written_point(self):
        derivative = app('calculus1', 'diff', fn('t', app('arith1', 'power', omv('t'), omi(2))))
        at_four = dict(kind='OMA', applicant=derivative, arguments=[omi(4)])
        with mp.workdps(45):
            self.assertAlmostEqual(value(term(at_four), {'t': 20}, True), 8)

    def test_rational_head_uses_sample_provenance(self):
        e = ('head', 'rubi1#Denominator', (('var', 'p'),))
        with mp.workdps(60):
            self.assertEqual(value(e, {None: frozenset({'p'}), 'p': mp.mpf(-2) / 3}, True), 3)
            with self.assertRaises(Unsupported):
                value(e, {None: frozenset(), 'p': mp.mpf(-2) / 3}, True)

    def test_coeff_is_polynomial_coefficient_not_value_at_anchor(self):
        body = ('app2', 'add', ('int', 7), ('app2', 'mul', ('int', 3), ('var', 'x')))
        e = ('bind', 'rubi1#Coeff', 'x', (body,), (('int', 1),))
        self.assertEqual(value(e, {'x': 20}, True), 3)

    def test_polynomial_quotient_and_remainder_binders(self):
        p = ('app2', 'add', ('pow', ('var', 'x'), ('int', 2)), ('int', 2))
        q = ('app2', 'sub', ('var', 'x'), ('int', 1))
        for name, expected in [('PolynomialQuotient', 5), ('PolynomialRemainder', 3)]:
            e = ('bind', 'rubi1#' + name, 'x', (p, q), (('int', 4),))
            self.assertEqual(value(e, {'x': 20}, True), expected)

    def test_printed_residual_jump_is_not_a_complex_local_match(self):
        x = ('var', 'x')
        log = ('app1', 'ln', x)
        d = dict(x='x', body=log, result=('var', 'I1'), integrals=[('I1', log)],
                 substs=[], conditions=[], excluded=[], offCutReal=[], offCutComplex=[])
        with mp.workdps(60):
            left = Sample({}, {}, '-2', {'I1': '0'})
            right = Sample({}, {}, '2', {'I1': '0'})
            self.assertEqual(local(d, left, False, check_continuity=True)[0], 'source branch discontinuity')
            self.assertEqual(local(d, right, False, check_continuity=True)[0], 'matches')

    def test_printed_recurrence_cannot_depend_on_primitive_anchor_values(self):
        # x*(2*I1-I2) has the right derivative for anchors on one line,
        # but I1 and I2 independently admit arbitrary constants.
        x, one = ('var', 'x'), ('int', 1)
        mul = lambda a, b: ('app2', 'mul', a, b)
        sub = lambda a, b: ('app2', 'sub', a, b)
        d = dict(x='x', body=one,
                 result=mul(x, sub(mul(('int', 2), ('var', 'I1')), ('var', 'I2'))),
                 integrals=[('I1', one), ('I2', sub(('int', 2), ('pow', x, ('int', -1))))],
                 substs=[], conditions=[], excluded=[], offCutReal=[], offCutComplex=[])
        with mp.workdps(100):
            self.assertEqual(replay(d, d, Sample({}, {}, '2', {}), True)[0], 'printed mismatch')

    def test_polylog_non_dilogarithm_orders_keep_the_head_domain(self):
        def polylog(s, z, real):
            return value(('head', 'rubi1#PolyLog', (('int', s), ('int', z))), {}, real)

        with mp.workdps(60):
            self.assertTrue(mp.almosteq(polylog(1, -2, True), -mp.log(3)))
            self.assertTrue(mp.almosteq(polylog(0, -2, False), -mp.mpf(2) / 3))
            with self.assertRaises(NoValue):
                polylog(0, 2, False)

    def test_nonpositive_order_expintegral_on_negative_axis(self):
        e = ('head', 'rubi1#ExpIntegralE', (('int', -1), ('int', -2)))
        self.assertAlmostEqual(value(e, {}, True), -mp.exp(2) / 4)
        self.assertAlmostEqual(value(e, {}, False), -mp.exp(2) / 4)
        with self.assertRaises(NoValue):
            value(('head', 'rubi1#ExpIntegralE', (('int', 1), ('int', -2))), {}, True)


if __name__ == '__main__':
    unittest.main()
