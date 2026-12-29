"""Numerical behavior of the condition-directed coverage audit."""
import unittest

import mpmath as mp

from range_conditions import holds, predicate
from range_sampling import Sample
from range_values import Function
from report_resampled_coverage import NOT_FOUND, ORIGINAL, UNKNOWN, revised
from resample_rule_coverage import new_result
from rule_coverage_samples import Projection, assignment, chart_points, concrete
from rule_coverage_terms import Compiled
from test_rule_coverage import app, fn, omi, omv


class DirectedSampling(unittest.TestCase):
    def test_constructs_a_nonzero_discriminant_equality_instance(self):
        a, b, c = map(lambda p: ('var', p), 'abc')
        condition = ('eq', ('pow', b, ('int', 2)), ('app2', 'mul', ('int', 4), ('app2', 'mul', a, c)))
        seed = Sample({'a': '2', 'b': '-6', 'c': '0'}, {}, '1')
        env = assignment({}, seed, [(Projection(condition, 'c', 0, 0),)], True)
        self.assertEqual(env['c'], mp.mpf('4.5'))
        self.assertTrue(holds(condition, env, True, {}))

    def test_samples_between_two_real_branch_points(self):
        def add(*a):
            return ('app2', 'add', *a)
        x = ('var', 'x')
        arg = add(('app2', 'mul', ('int', 16), x), ('int', -83))
        d = dict(x='x', body=('app1', 'arccos', arg), result=x, conditions=[], integrals=[], substs=[],
                 excluded=[], offCutReal=[], offCutComplex=[])
        sample = Sample({}, {}, '0')
        points = chart_points(d, sample, True, ('0', '1', '-1', '2', '3', '4'), 6, 0)
        self.assertTrue(any(mp.mpf(82)/16 < mp.mpf(t) < mp.mpf(84)/16 for t in points))

    def test_stationary_point_is_not_local_constancy(self):
        x = 'x'
        f = ('fn', 'u', (('var', x),))
        env = {None: frozenset()}
        for real in (True, False):
            for body in concrete(x):
                fs = {'u': Function(x, body)}
                self.assertTrue(predicate('osr1#nonconstant', x, [f], [], env, real, fs))
                self.assertTrue(predicate('osr1#defined_near', x, [f, f], [], env, real, fs))
            self.assertFalse(predicate('osr1#nonconstant', x, [f], [], env, real, {'u': 2}))

    def test_pattern_map_aligns_nested_commuted_products(self):
        x, t, a, b = map(omv, ['x', 't', 'a', 'b'])
        expr = app('arith1', 'times', b, app('arith1', 'times', t, a))
        integral = app('calculus1', 'int', fn('t', expr))
        rule = dict(pattern=integral, replacement=fn('t', integral), full=['real'], integer=[],
                    conditions=[app('relation1', 'gt', b, omi(0)), app('relation1', 'gt', omi(0), a)])
        c = Compiled(rule, align_roles=True)
        origin = ('x', ('app2', 'mul', ('app2', 'mul', ('var', 'u'), ('var', 'v')), ('var', 'x')))
        self.assertTrue(c.covers(origin, {None: {'u', 'v'}, 'u': 3, 'v': -2}, {}, True, 1))
        self.assertFalse(c.covers(origin, {None: {'u', 'v'}, 'u': 3, 'v': 2}, {}, True, 1))

    def test_finite_search_does_not_claim_original_coverage(self):
        old = dict(verdict=UNKNOWN, reason='old budget', witness='')
        result = new_result() | dict(comparable=8, status='budget exhausted', passes=[['second', 'budget exhausted', 10, 23]])
        row = revised(old, result)
        self.assertEqual(row['verdict'], NOT_FOUND)
        self.assertEqual(row['comparable samples'], 8)
        self.assertIn('budget exhausted', row['reason'])
        row = revised(old, new_result() | dict(status='original', original='id'))
        self.assertEqual(row['verdict'], ORIGINAL)


if __name__ == '__main__':
    unittest.main()
