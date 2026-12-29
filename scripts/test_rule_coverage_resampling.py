"""Numerical behavior of the condition-directed coverage audit."""
import random
import unittest

import mpmath as mp

from range_conditions import holds, predicate
from range_sampling import Sample
from range_values import Function, value
from report_resampled_coverage import EMPTY_REAL, NOT_FOUND, NUMERICAL_LEAD, ORIGINAL, UNKNOWN, candidates, lead_key, revised
from resample_rule_coverage import lead_chart, new_result
from rule_coverage_printed import bind_integer_parts, numerical_translation
from rule_coverage_samples import Projection, assignment, chart_points, chosen_controls, concrete, function_charts
from rule_coverage_terms import Compiled, remap
from test_rule_coverage import app, fn, omi, omv


class DirectedSampling(unittest.TestCase):
    def test_lead_must_match_beyond_an_accidental_point_of_contact(self):
        x = ('var', 'x')
        d = dict(x='x', body=x, result=x, integrals=[], substs=[], conditions=[],
                 excluded=[], offCutReal=[], offCutComplex=[])
        with mp.workdps(120):
            self.assertEqual(lead_chart(d, Sample({}, {}, '1'), True)[0], 'rejected lead')
            d['body'] = ('int', 1)
            self.assertEqual(lead_chart(d, Sample({}, {}, '1'), True)[0], 'matches')

    def test_lead_rejects_a_wrong_tiny_derivative(self):
        x = ('var', 'x')
        small = ('pow', ('int', 10), ('int', -18))
        d = dict(x='x', body=small, result=('app2', 'mul', x, ('app2', 'mul', ('int', 2), small)),
                 integrals=[], substs=[], conditions=[], excluded=[], offCutReal=[], offCutComplex=[])
        with mp.workdps(120):
            self.assertEqual(lead_chart(d, Sample({}, {}, '1'), True)[0], 'rejected lead')

    def test_constructs_a_nonzero_discriminant_equality_instance(self):
        a, b, c = map(lambda p: ('var', p), 'abc')
        condition = ('eq', ('pow', b, ('int', 2)), ('app2', 'mul', ('int', 4), ('app2', 'mul', a, c)))
        seed = Sample({'a': '2', 'b': '-6', 'c': '0'}, {}, '1')
        env = assignment({}, seed, [(Projection(condition, 'c', 0, 0),)], True)
        self.assertEqual(env['c'], mp.mpf('4.5'))
        self.assertTrue(holds(condition, env, True, {}))

    def test_constructs_rational_equality_and_monomial_fibres(self):
        p = ('var', 'p')
        den = ('app2', 'add', p, ('int', 2))
        ratio = ('app2', 'div', p, den)
        rational = ('eq', ratio, ('app2', 'div', ('int', 3), ('int', 5)))
        fourth = ('eq', ('pow', p, ('int', 4)), ('int', 16))
        seed = Sample({'p': '1'}, {}, '0')
        for c, expected in ((rational, 3), (fourth, -2)):
            with self.subTest(condition=c):
                env = assignment({}, seed, [(Projection(c, 'p', 1, 0),)], True)
                self.assertTrue(holds(c, env, True, {}))
                self.assertAlmostEqual(env['p'], expected)

    def test_constructs_interior_to_a_non_strict_sign_constraint(self):
        a = ('var', 'a')
        sign = ('ge', ('int', 0), a)
        seed = Sample({'a': '2'}, {}, '0')
        env = assignment({}, seed, [(Projection(sign, 'a', 0, 2),)], True)
        self.assertLess(env['a'], 0)
        self.assertTrue(holds(sign, env, True, {}))

    def test_constructs_integer_square_root_and_denominator_region(self):
        a = ('var', 'a')
        root = ('int', ('app2', 'root', ('app2', 'sub', a, ('int', 1)), ('int', 2)))
        denominator = ('gt', ('head', 'rubi1#Denominator', (a,)), ('int', 3))
        seed = Sample({'a': '2/3'}, {}, '0')
        for c, offset in ((root, 6), (denominator, -1)):
            with self.subTest(condition=c):
                env = assignment({}, seed, [(Projection(c, 'a', 0, offset),)], True)
                self.assertTrue(holds(c, env, True, {}))

    def test_constancy_chart_uses_other_concrete_functions(self):
        x = ('var', 'x')
        u, v, w = [('fn', name, (x,)) for name in ('u', 'v', 'w')]
        diff = ('bind', 'calculus1#diff', 'x', (w,), (x,))
        den = ('app2', 'mul', v, diff)
        c = ('pred', 'audit#RationalConstant', 'x', [('app2', 'div', u, den)], [])
        seed = {'u': Function('x', x), 'v': Function('x', ('int', 3)),
                'w': Function('x', ('pow', x, ('int', 3)))}
        fs = function_charts(dict(x='x', conditions=[c]), seed, 2)
        self.assertTrue(holds(c, {}, True, fs))
        self.assertEqual(value(u, {'x': mp.mpf(2)}, True, fs), 108)

    def test_coupled_equalities_try_another_parameter_instead_of_undoing_a_constraint(self):
        a, b = ('var', 'a'), ('var', 'b')
        same, fixed = ('eq', a, b), ('eq', b, ('int', 2))
        seed = Sample({'a': '0', 'b': '1'}, {}, '1')
        recipes = [(Projection(same, 'b', 0, 0), Projection(same, 'a', 0, 0)),
                   (Projection(fixed, 'b', 0, 0),)]
        env = assignment({}, seed, recipes, True, coupled=True)
        self.assertTrue(all(holds(c, env, True, {}) for c in (same, fixed)))

    def test_constructs_a_point_inside_a_narrow_quadratic_sign_region(self):
        p = ('var', 'p')
        q = ('app2', 'sub', ('int', 1), ('app2', 'mul', ('int', 100), ('pow', p, ('int', 2))))
        condition = ('gt', q, ('int', 0))
        seed = Sample({'p': '3'}, {}, '0')
        repaired = assignment({}, seed, [(Projection(condition, 'p', 0, 4),)], True)
        self.assertTrue(holds(condition, repaired, True, {}))

    def test_refinement_repairs_one_disjunct_not_two_incompatible_equalities(self):
        a = ('var', 'a')
        left, right = (('eq', a, ('int', v)) for v in (0, 1))
        clause = ('or', left, right)
        choices = [chosen_controls([clause], ['a'], random.Random(i)) for i in range(8)]
        self.assertTrue(all(len(choice) == 1 for choice in choices))
        self.assertEqual({choice[0][0] for choice in choices}, {left, right})

    def test_printed_rational_function_test_on_concrete_functions(self):
        from range_sampling import state
        x = ('var', 'x')
        d = numerical_translation(('Int[u_, x_symbol]', '{RationalFunctionQ[u, x]}', 'Int[u, x]'))
        d.update(excluded=[], offCutReal=[], offCutComplex=[])
        ratio = ('app2', 'div', x, ('app2', 'add', x, ('int', 1)))
        self.assertFalse(state(d, Sample({}, {'u': Function('x', ratio)}, '1'), True))
        sine = Function('x', ('app1', 'sin', x))
        self.assertTrue(state(d, Sample({}, {'u': sine}, '1'), True))

    def test_checks_written_zero_coefficient_despite_implicit_nonzero_match(self):
        src = ('Int[Add[a_, Multiply[b_, x_]], x_symbol]', '{FreeQ[{a,b},x], EqQ[a,0]}',
               'Int[Multiply[b,x],x]')
        d = numerical_translation(src)
        self.assertIn(['NeQ', 'a', 0], d['syntactic'])
        self.assertTrue(all(holds(c, {'a': 0, 'b': 2}, True, {}) for c in d['conditions']))
        self.assertFalse(all(holds(c, {'a': 1, 'b': 2}, True, {}) for c in d['conditions']))

    def test_written_rational_identity_does_not_certify_exported_total_identity(self):
        x = ('var', 'x')
        rx = ('app2', 'div', x, x)
        for real in (True, False):
            for name, expected in [('audit#RationalIdentity', True), ('osr1#agree', True), ('osr1#identity', False)]:
                with self.subTest(domain=real, predicate=name):
                    self.assertEqual(predicate(name, 'x', [rx, ('int', 1)], [], {}, real, {}), expected)
        self.assertFalse(predicate('audit#RationalIdentity', 'x', [rx, x], [], {}, True, {}))
        self.assertFalse(predicate('audit#RationalConstant', 'x',
            [('app2', 'div', x, ('int', 0))], [], {}, True, {}))

    def test_global_transcendental_guards_can_be_refuted_on_concrete_functions(self):
        x = ('var', 'x')
        f = ('fn', 'u', (x,))
        sine = ('app1', 'sin', x)
        fs = {'u': Function('x', sine)}
        for real in (True, False):
            self.assertFalse(predicate('osr1#constant', 'x', [f], [], {}, real, fs))
            for name in ('osr1#identity', 'osr1#agree'):
                self.assertTrue(predicate(name, 'x', [f, sine], [], {}, real, fs))
                self.assertFalse(predicate(name, 'x', [f, ('app1', 'exp', x)], [], {}, real, fs))

    def test_constructs_rational_charts_from_a_squared_equality(self):
        x = ('var', 'x')
        f = ('fn', 'u', (x,))
        reciprocal = ('app2', 'div', ('int', 2), ('app2', 'add', x, ('int', 1)))
        square = lambda v: ('pow', v, ('int', 2))
        test = ('pred', 'audit#RationalIdentity', 'x',
                [square(('app2', 'sub', ('int', 1), f)), square(reciprocal)], [])
        seed = {'u': Function('x', x)}
        pos, neg = [function_charts(dict(x='x', conditions=[test]), seed.copy(), i) for i in (0, 1)]
        for fs in (pos, neg):
            self.assertTrue(holds(test, {}, True, fs))
        self.assertNotEqual(value(f, {'x': mp.mpf(2)}, True, pos), value(f, {'x': mp.mpf(2)}, True, neg))

    def test_inert_trig_test_supplies_a_concrete_sine(self):
        from rule_coverage_selectors import numerical_inputs
        src, omitted = numerical_inputs(('Int[F_[Add[a_, x_]], x_symbol]',
            '{FreeQ[a,x], InertTrigQ[F]}', 'Int[ActivateTrig[F[Add[a,x]]], x]'))
        d = numerical_translation(src)
        self.assertEqual(omitted, [])
        self.assertAlmostEqual(value(d['body'], {'a': mp.mpf(2), 'x': mp.mpf(1)}, True), mp.sin(3))
        self.assertEqual(d['body'], d['integrals'][0][1])

    def test_concrete_unary_head_aligns_to_exported_function_role(self):
        from rule_coverage_alignment import maps
        x, y = ('var', 'x'), ('var', 'y')
        origin = ('x', ('app1', 'sin', ('app2', 'add', ('var', 'a'), x)))
        variant = ('y', ('fn', 'F', (('app2', 'add', ('var', 'b'), y),)))
        captures, functions = next(maps(origin, variant, {}, {}, True, set()))
        env, fs = remap({None: {'a'}, 'a': mp.mpf(2)}, {}, {'b': captures['b'][1]}, functions, True)
        self.assertAlmostEqual(value(variant[1], env | {'y': mp.mpf(1)}, True, fs), mp.sin(3))

    def test_ordered_test_reads_a_constant_affine_determinant(self):
        from range_sampling import state
        src = ('Int[Multiply[u_,v_],x_symbol]', '{PiecewiseLinearQ[u,v,x]}',
               'With[{Set[a,D[u,x]],Set[b,D[v,x]]},'
               'Condition[Int[Multiply[u,v],x],PosQ[Add[Multiply[b,u],Multiply[-1,a,v]]]]]')
        d = numerical_translation(src)
        d.update(excluded=[], offCutReal=[], offCutComplex=[])
        x = ('var', 'x')
        linear = Function('x', x)
        shifted = Function('x', ('app2', 'add', x, ('int', 1)))
        self.assertFalse(state(d, Sample({}, {'u': shifted, 'v': linear}, '2'), False))
        self.assertTrue(state(d, Sample({}, {'u': linear, 'v': shifted}, '2'), False))

    def test_both_piecewise_linear_arguments_have_to_pass(self):
        from range_sampling import state
        x = ('var', 'x')
        d = numerical_translation(('Int[Multiply[u_, v_], x_symbol]',
            '{PiecewiseLinearQ[u, v, x]}', 'Int[Multiply[u, v], x]'))
        d.update(excluded=[], offCutReal=[], offCutComplex=[])
        linear = Function('x', x)
        quadratic = Function('x', ('pow', x, ('int', 2)))
        self.assertFalse(state(d, Sample({}, {'u': linear, 'v': linear}, '1'), True))
        self.assertTrue(state(d, Sample({}, {'u': linear, 'v': quadratic}, '1'), True))

    def test_constructs_polynomial_coefficients_jointly_with_its_degree(self):
        from range_sampling import state
        from rule_coverage_samples import assignments_agree, seeds
        d = numerical_translation(('Int[u_, x_symbol]',
            '{PolyQ[u,x], EqQ[Expon[u,x],4], EqQ[Coeff[u,x,2],7]}', 'Int[u,x]'))
        d.update(excluded=[], offCutReal=[], offCutComplex=[])
        seed, recipes, _ = next(seeds(d, True, 1, refine=True, global_charts=True))
        self.assertTrue(state(d, seed, True))
        filled = assignments_agree(d, seed, recipes, True, seed.x)
        self.assertFalse(state(d, filled, True))

    def test_constructs_a_nonintegral_order_of_the_required_denominator(self):
        from rule_coverage_samples import assignments_agree
        d = numerical_translation(('Int[Power[x_, n_], x_symbol]',
            '{FreeQ[n,x], EqQ[Denominator[n], 11]}', 'Int[Power[x, n], x]'))
        d.update(excluded=[], offCutReal=[], offCutComplex=[])
        from range_sampling import state
        condition = next(c for c in d['conditions'] if c[0] == 'eq')
        seed = Sample({'n': '1/2'}, {}, '1')
        recipes = [(Projection(condition, 'n', 0, -2),)]
        fixed = assignments_agree(d, seed, recipes, True, seed.x)
        self.assertEqual(fixed.params['n'], '-21/11')
        self.assertFalse(state(d, fixed, True))

    def test_irrational_order_survives_precise_sampling_and_role_alignment(self):
        from rule_coverage_samples import assignments_agree
        from range_statements import Unsupported
        c = ('nrat', ('var', 'n'))
        seed = Sample({'p': 'sqrt(2)'}, {}, '1')
        with mp.workdps(120):
            sample = assignments_agree({}, seed, [], True, '1')
            env, _ = sample.at_precision({}, True)
            aligned, fs = remap(env, {}, {'n': 'p'}, {}, True)
            self.assertTrue(holds(c, aligned, True, fs))
            with self.assertRaises(Unsupported):
                holds(c, {'n': aligned['n']}, True, {})

    def test_constructs_an_open_chart_between_biquadratic_roots(self):
        x = ('var', 'x')
        rad = ('app2', 'sub', ('int', 1), ('pow', ('app2', 'sub', ('pow', x, ('int', 2)),
                                                  ('int', 25)), ('int', 2)))
        root = ('app2', 'root', rad, ('int', 2))
        d = dict(x='x', body=('int', 1), result=root, conditions=[], integrals=[], substs=[],
                 excluded=[], offCutReal=[], offCutComplex=[])
        points = chart_points(d, Sample({}, {}, '1'), True, ('-1', '0', '1', '2'), 2, 0,
                              refine=True, result_chart=True)
        self.assertTrue(all(value(root, {'x': mp.mpf(p)}, True) > 0 for p in points))

    def test_concrete_disequality_distinguishes_different_functions(self):
        from range_sampling import state
        x = ('var', 'x')
        d = numerical_translation(('Int[u_, x_symbol]', '{NeQ[u,x]}', 'Int[u,x]'))
        d.update(excluded=[], offCutReal=[], offCutComplex=[])
        self.assertTrue(state(d, Sample({}, {'u': Function('x', x)}, '1'), True))
        self.assertFalse(state(d, Sample({}, {'u': Function('x', ('pow', x, ('int', 2)))}, '1'), True))

    def test_rewrites_a_domain_mask_to_a_total_zero_not_an_undefined_zero(self):
        from range_statements import Unsupported
        x = ('var', 'x')
        zero = ('int', 0)
        source = ('app2', 'mul', zero, ('app1', 'ln', x))
        self.assertTrue(predicate('osr1#rewrites', 'x', [source, zero], [], {}, False, {}))
        bad = ('app2', 'div', zero, zero)
        with self.assertRaises(Unsupported):
            predicate('osr1#rewrites', 'x', [source, bad], [], {}, False, {})

    def test_global_positivity_with_a_parameterized_polynomial(self):
        x = ('var', 'x')
        body = ('app2', 'add', ('pow', x, ('var', 'n')), ('int', 1))
        self.assertTrue(predicate('osr1#above', 'x', [body, ('int', 0)], [], {'n': 2}, True, {}))
        self.assertFalse(predicate('osr1#above', 'x', [body, ('int', 0)], [], {'n': 2}, False, {}))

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

    def test_nonconstant_composition_is_certified_without_an_entire_domain(self):
        x = ('var', 'x')
        sq = ('pow', x, ('int', 2))
        expr = ('app1', 'arccosh', ('pow', sq, ('int', -1)))
        self.assertTrue(predicate('osr1#nonconstant', 'x', [expr], [], {}, True, {}))
        zero_multiple = ('app2', 'mul', ('int', 0), expr)
        from range_statements import Unsupported
        with self.assertRaises(Unsupported):
            predicate('osr1#nonconstant', 'x', [zero_multiple], [], {}, True, {})

    def test_constructs_a_polynomial_divisible_by_the_written_divisor(self):
        from range_sampling import state
        x = ('var', 'x')
        src = ('Int[Multiply[Px_, Power[Add[a_, x_], 2]], x_symbol]',
               '{FreeQ[a,x], PolyQ[Px,x], EqQ[PolynomialRemainder[Px,Add[a,x],x],0]}',
               'Int[Multiply[Px, Power[Add[a,x], 2]], x]')
        d = numerical_translation(src)
        d.update(excluded=[], offCutReal=[], offCutComplex=[])
        wrong = {'Px': Function('x', x)}
        self.assertTrue(state(d, Sample({'a': '3'}, wrong, '1'), True))
        chart = function_charts(d, dict(wrong), 2)
        self.assertFalse(state(d, Sample({'a': '3'}, chart, '1'), True))

    def test_global_differentiability_does_not_skip_branch_endpoints(self):
        from range_statements import Unsupported
        x = ('var', 'x')
        safe = ('app1', 'arctanh', ('pow', x, ('int', -1)))
        cusp = ('app2', 'root', ('pow', x, ('int', 2)), ('int', 2))
        self.assertTrue(predicate('osr1#differentiable', 'x', [safe], [], {}, True, {}))
        with self.assertRaises(Unsupported):
            predicate('osr1#differentiable', 'x', [cusp], [], {}, True, {})
        with self.assertRaises(Unsupported):
            predicate('osr1#differentiable', 'x', [('app1', 'ln', x)], [], {}, False, {})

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

    def test_exported_pattern_uses_exact_specialization_of_source_coefficients(self):
        from check_rule_coverage import union
        x = omv('x')
        square = app('arith1', 'power', x, omi(2))
        integral = app('calculus1', 'int', fn('x', square))
        rule = dict(pattern=integral, replacement=fn('x', integral), full=['complex'], integer=[], conditions=[])
        c = Compiled(rule, align_roles=True)
        t = ('var', 't')
        source = ('t', ('app2', 'add', ('app2', 'mul', ('var', 'a'), ('app1', 'sin', t)),
                        ('app2', 'mul', ('var', 'b'), ('fn', 'P', (t,)))))
        fs = {'P': Function('t', ('pow', t, ('int', 2)))}
        env = {None: {'a', 'b'}, 'a': 0, 'b': 1}
        self.assertEqual(union([('candidate', c)], source, env, fs, False, 1)[0], 'covered')
        self.assertEqual(union([('candidate', c)], source, env | {'a': mp.mpf('1e-90')}, fs, False, 1)[0], 'unknown')

    def test_exported_scalar_role_can_capture_a_product_of_constants(self):
        x, a = map(omv, ['x', 'a'])
        integral = app('calculus1', 'int', fn('x', app('arith1', 'times', a, x)))
        rule = dict(pattern=integral, replacement=fn('x', integral), full=['real'], integer=[],
                    conditions=[app('relation1', 'eq', a, omi(6))])
        c = Compiled(rule, align_roles=True)
        origin = ('t', ('app2', 'mul', ('var', 'b'), ('app2', 'mul', ('var', 't'), ('var', 'd'))))
        self.assertTrue(c.covers(origin, {None: {'b', 'd'}, 'b': 2, 'd': 3}, {}, True, 1))
        self.assertFalse(c.covers(origin, {None: {'b', 'd'}, 'b': 2, 'd': 4}, {}, True, 1))

    def test_global_check_accepts_a_concrete_total_sample_not_an_arbitrary_function(self):
        d = numerical_translation(('Int[u_, x_symbol]', '{EqQ[u, x]}', 'Int[x, x]'))
        c, = d['conditions']
        self.assertTrue(holds(c, {}, True, {'u': Function('x', ('var', 'x'))}))
        self.assertFalse(holds(c, {}, True, {'u': 2}))

    def test_concrete_sampler_constructs_the_degree_required_by_a_written_test(self):
        x = ('var', 'x')
        expo = ('bind', 'rubi1#Expon', 'x', [('fn', 'u', [x])], [])
        c = ('eq', expo, ('int', 4))
        sample = {'u': Function('x', x)}
        self.assertFalse(holds(c, {}, True, sample))
        self.assertTrue(holds(c, {}, True, function_charts({'x': 'x', 'conditions': [c]}, sample, 2)))

    def test_polynomial_in_x_squared_checks_the_concrete_exponents(self):
        x = ('var', 'x')
        condition = '{PolyQ[u, Power[x, 2]]}'
        rule = ('Int[u_, x_symbol]', condition, 'Int[u, x]')
        for positive in (True, False):
            written = condition if positive else '{Not[PolyQ[u, Power[x, 2]]]}'
            c, = numerical_translation((rule[0], written, rule[2]))['conditions']
            for degree in (1, 2, 3, 4):
                fs = {'u': Function('x', ('pow', x, ('int', degree)))}
                self.assertEqual(holds(c, {}, True, fs), (degree % 2 == 0) == positive)

    def test_reads_a_local_inert_trig_factor_through_its_active_chart(self):
        from rule_coverage_selectors import numerical_inputs
        src = ('Int[F_[Add[a_,Multiply[b_,x_]]],x_symbol]', '{FreeQ[{a,b},x], InertTrigQ[F]}',
               'With[{Set[v,ActivateTrig[F[Add[a,Multiply[b,x]]]]]}, Int[NonfreeFactors[v,x],x]]')
        prepared, _ = numerical_inputs(src)
        d = numerical_translation(prepared)
        self.assertAlmostEqual(value(d['integrals'][0][1], {'a': 1, 'b': 2, 'x': 1}, False), mp.sin(3))
        self.assertFalse(all(holds(c, {'a': 1, 'b': -2}, False, {}) for c in d['conditions']))

    def test_existing_special_functions_respect_their_exported_domains(self):
        from range_values import NoValue, head
        self.assertAlmostEqual(head('rubi1#LogGamma', [mp.mpf(3)], True), mp.log(2))
        with self.assertRaises(NoValue):
            head('rubi1#LogGamma', [-1], True)
        with self.assertRaises(NoValue):
            head('rubi1#LogIntegral', [1], False)
        self.assertAlmostEqual(head('rubi1#HypergeometricPFQ', [0, mp.mpf('0.5')], True), mp.exp(mp.mpf('0.5')))
        with self.assertRaises(NoValue):
            head('rubi1#HypergeometricPFQ', [1, 1, 0, mp.mpf('0.5')], True)

    def test_free_factor_is_read_only_on_the_positive_affine_trig_chart(self):
        from rule_coverage_selectors import numerical_inputs
        src = ('Int[sin[Add[a_, Multiply[b_, x_]]], x_symbol]', '{FreeQ[{a,b}, x]}',
               'Multiply[FreeFactors[Sin[Add[a, Multiply[b, x]]], x], Int[Sin[Add[a, Multiply[b, x]]], x]]')
        prepared, omitted = numerical_inputs(src)
        self.assertFalse(omitted)
        d = numerical_translation(prepared)
        self.assertTrue(all(holds(c, {'a': 1, 'b': 2}, False, {}) for c in d['conditions']))
        self.assertFalse(all(holds(c, {'a': 1, 'b': -2}, False, {}) for c in d['conditions']))

    def test_finite_module_uses_the_printed_root_on_the_unit_fibre(self):
        from rule_coverage_selectors import numerical_inputs
        from resample_rule_coverage import lead_chart
        src = ('Int[Multiply[a_, x_], x_symbol]', '{FreeQ[a, x]}',
               'Module[{Set[r, Numerator[Rt[a, 2]]], k, u}, '
               'CompoundExpression[Set[u, Int[Multiply[r, k, x], x]], '
               'Multiply[Power[3, -1], Sum[u, {k, 1, 2}]]]]')
        prepared, omitted = numerical_inputs(src, program_charts=True)
        self.assertFalse(omitted)
        d = numerical_translation(prepared)
        d.update(excluded=[], offCutReal=[], offCutComplex=[])
        with mp.workdps(120):
            seed = Sample({'a': '1'}, {}, '2', {h: '0' for h, _ in d['integrals']})
            self.assertTrue(all(holds(c, {'a': 1}, True, {}) for c in d['conditions']))
            self.assertFalse(all(holds(c, {'a': 4}, True, {}) for c in d['conditions']))
            self.assertEqual(lead_chart(d, seed, True)[0], 'matches')

    def test_conditional_module_checks_its_quotient_on_the_whole_chart(self):
        from range_sampling import state
        from rule_coverage_selectors import numerical_inputs
        src = ('Int[u_, x_symbol]', '{True}',
               'Module[{q}, Condition[Multiply[q, Power[x, 2]], '
               'And[Not[FalseQ[Set[q, DerivativeDivides[Power[x, 2], u, x]]]]]]]')
        prepared, omitted = numerical_inputs(src, program_charts=True)
        self.assertTrue(omitted)
        d = numerical_translation(prepared)
        d.update(excluded=[], offCutReal=[], offCutComplex=[])
        x = ('var', 'x')
        linear = Function('x', ('app2', 'mul', ('int', 6), x))
        square = Function('x', ('app2', 'mul', ('int', 6), ('pow', x, ('int', 2))))
        with mp.workdps(120):
            matching = Sample({}, {'u': linear}, '1')
            self.assertFalse(state(d, matching, True))
            self.assertEqual(lead_chart(d, matching, True)[0], 'matches')
            self.assertTrue(state(d, Sample({}, {'u': square}, '1'), True))

    def test_module_chart_leaves_a_free_summation_index_unsupported(self):
        from rule_coverage_programs import locally_initialized_module
        from status_inventory import parse_full_form
        module = parse_full_form('Module[{k, u}, CompoundExpression[Set[u, k], Add[u, Sum[u, {k, 1, 2}]]]]')
        self.assertEqual(locally_initialized_module(module), module)

    def test_rhs_condition_relaxes_only_the_selector(self):
        from rule_coverage_selectors import numerical_inputs
        src = ('Int[Multiply[a_, x_], x_symbol]', '{FreeQ[a, x]}',
               'Condition[Int[Multiply[a, x], x], And[BinomialQ[Add[a, x], x], NeQ[a, 0]]]')
        relaxed, tests = numerical_inputs(src)
        self.assertEqual(tests, [['BinomialQ', ['Add', 'a', 'x'], 'x']])
        conditions = numerical_translation(relaxed)['conditions']
        self.assertFalse(all(holds(c, {'a': 0}, True, {}) for c in conditions))
        self.assertTrue(all(holds(c, {'a': 1}, True, {}) for c in conditions))

    def test_written_mod_uses_the_sample_order_and_modulus_sign(self):
        d = numerical_translation(('Int[Power[x_, n_], x_symbol]', '{FreeQ[n,x]}',
                                    'Mod[n, -3]'))
        env, _ = Sample({'n': '7/2'}, {}, '1').at_precision({}, True)
        self.assertEqual(value(d['result'], env, True), -mp.mpf('2.5'))

    def test_printed_split_is_recomputed_without_rounding_to_an_integer(self):
        order = ('app2', 'mul', ('int', -1), ('var', 'p'))
        sample = Sample({'p': '1.9999999999999999999999999999999999999999999'}, {'k': -2}, '1')
        actual = bind_integer_parts({'integer_parts': [('k', order)]}, sample)
        self.assertEqual(actual.functions['k'], -1)

    def test_exported_unary_role_can_capture_a_concrete_polynomial(self):
        x = omv('x')
        px = {'kind': 'OMA', 'applicant': omv('p'), 'arguments': [x]}
        integral = app('calculus1', 'int', fn('x', px))
        guard = app('rubi1', 'PolyQ', fn('x', px))
        rule = dict(pattern=integral, replacement=fn('x', integral), full=['real'], integer=[], conditions=[guard])
        c = Compiled(rule, align_roles=True)
        origin = ('t', ('app2', 'add', ('var', 'a'), ('pow', ('var', 't'), ('int', 2))))
        self.assertTrue(c.covers(origin, {'a': 2, None: {'a'}}, {}, True, 1))

    def test_auxiliary_function_assignment_requires_a_satisfying_witness(self):
        from check_rule_coverage import union
        from test_rule_coverage import rule
        witness = {'kind': 'OMA', 'applicant': omv('f'), 'arguments': [omv('p')]}
        for target, expected in [(2, 'covered'), (13, 'unknown')]:
            c = Compiled(rule([app('relation1', 'eq', witness, omi(target))]), align_roles=True)
            result, _ = union([('candidate', c)], c.pat, {None: {'p'}, 'p': 2}, {}, True, 2)
            self.assertEqual(result, expected)

    def test_parameter_renaming_preserves_parameters_captured_by_a_function(self):
        env = {'a': 5, 'b': 2, None: {'a', 'b'}}
        fs = {'u': Function('x', ('app2', 'add', ('var', 'a'), ('var', 'x')))}
        mapped, functions = remap(env, fs, {'a': 'b', 'b': 'a'}, {'v': ('u', False)}, True)
        self.assertEqual(mapped['a'], 2)
        self.assertEqual(value(('fn', 'v', (('int', 1),)), mapped, True, functions), 6)

    def test_lead_is_routed_by_exact_edition_and_domain(self):
        from replay_coverage_leads import condition_families, owner
        from rule_coverage_inventory import Family
        path = '1/1.1.1.3 Example'
        release = Family([('4.17.3.0', path, 70)], work_locators=['r:1.1.1.3:70'])
        later = Family([('4.17.3.0', path, 71)], work_locators=['l:1.1.1.3:70'])
        review = dict(rule='l:1.1.1.3:70', domain='complex')
        task = condition_families([release, later], [review])
        self.assertEqual(task, {(later.name, 'complex'): {review['rule']}})
        self.assertEqual(owner(review['rule']), 'D')

    def test_update_only_settles_a_lead_with_a_matching_replay_sample(self):
        old = dict(verdict=UNKNOWN, reason='old budget', witness='{"x":"1"}', domain='real', section='1.1',
                   **{'original rule': 'rule', 'proved variants': 'old'})
        lead, = candidates(old, None)
        review = {'replay_120': 'covered', 'replay_detail': 'cut-free-variant'}
        wrong = lead | dict(evidence='{"x":"2"}')
        self.assertEqual(revised(old, None, {lead_key(wrong): review})['verdict'], UNKNOWN)
        got = revised(old, None, {lead_key(lead): review})
        self.assertEqual(got['verdict'], NOT_FOUND)
        self.assertEqual(got['comparable samples'], 1)
        self.assertIn('cut-free-variant', got['reason'])
        outside = {'replay_120': 'outside', 'replay_detail': {'failed_exported_tests': {
            'signed-variant': [{'false guard': ['gt', ['var', 'p'], ['int', 0]]}]}}}
        got = revised(old, None, {lead_key(lead): outside})
        self.assertEqual(got['verdict'], UNKNOWN)
        self.assertIn('signed-variant: {"false guard":["gt",["var","p"],["int",0]]}', got['reason'])
        outside['replay_detail']['excluded'] = ['signed-variant', 'unresolved-variant']
        self.assertEqual(revised(old, None, {lead_key(lead): outside})['verdict'], UNKNOWN)
        outside['replay_detail']['excluded'] = ['signed-variant']
        got = revised(old, None, {lead_key(lead): outside})
        self.assertEqual(got['verdict'], NUMERICAL_LEAD)
        self.assertIn('not a proof of a gap', got['reason'])

    def test_incompatible_real_squares_are_not_a_failed_search(self):
        from rule_coverage_empty import empty_real
        a, b = ('var', 'a'), ('var', 'b')
        zero = ('int', 0)
        square = lambda e: ('pow', e, ('int', 2))
        isotropic = ('eq', ('app2', 'add', square(a), square(b)), zero)
        nonzero = ('ne', b, zero)
        self.assertIsNone(empty_real([isotropic]))  # a = b = 0 works
        self.assertIsNone(empty_real([isotropic, ('or', nonzero, ('eq', a, zero))]))
        certificate = empty_real([isotropic, nonzero])
        old = dict(verdict=UNKNOWN, reason='no sample', witness='', domain='real', section='4.1',
                   **{'original rule': 'rule'})
        result = new_result() | dict(status='empty real chart', empty_certificate=certificate)
        row = revised(old, result)
        self.assertEqual(row['verdict'], EMPTY_REAL)
        self.assertEqual(row['comparable samples'], 0)
        self.assertEqual(certificate['impossible real comparison'], isotropic)

    def test_polynomial_quotient_roles_preserve_the_sample(self):
        from check_rule_coverage import union
        t = omv('t')
        p, q = ({'kind': 'OMA', 'applicant': omv(role), 'arguments': [t]} for role in ('P', 'Q'))
        body = app('arith1', 'times', p, app('arith1', 'power', q, omi(-1)))
        integral = app('calculus1', 'int', fn('t', body))
        target = dict(pattern=integral, replacement=fn('t', integral), full=['real'], integer=[],
                      conditions=[app('rubi1', 'PolyQ', fn('t', z)) for z in (p, q)])
        variants = [('quotient', Compiled(target, align_roles=True))]
        x = ('var', 'x')
        expr = ('fn', 'R', [x])
        p, q = (('app2', 'add', x, ('int', k)) for k in (2, 3))
        fs = {'R': Function('x', ('app2', 'div', p, q))}
        origin = 'x', expr
        self.assertEqual(union(variants, origin, {None: set()}, fs, True, mp.mpf(1))[0], 'covered')
        self.assertEqual(union(variants, origin, {None: set()}, fs, True, mp.mpf(-3))[0], 'unknown')
        fs['R'] = Function('x', ('app1', 'sin', x))
        self.assertEqual(union(variants, origin, {None: set()}, fs, True, mp.mpf(1))[0], 'unknown')

    def test_written_constant_quotient_role_is_not_a_pointwise_division(self):
        from rule_coverage_alignment import guarded_roles
        x = ('var', 'x')
        u = ('fn', 'u', (x,))
        ratio = ('app2', 'mul', u, ('pow', x, ('int', -1)))
        guard = ('pred', 'audit#RationalConstant', 'x', (ratio,), ())
        fs = {'u': Function('x', ('app2', 'mul', ('int', 3), x))}
        (_, mapped), env = guarded_roles(u, 'x', [guard], {}, fs, True, mp.mpf(2))
        self.assertNotEqual(mapped, u)
        self.assertEqual(value(mapped, env | {'x': mp.mpf(4)}, True, fs), 12)
        fs['u'] = Function('x', ('pow', x, ('int', 2)))
        self.assertEqual(guarded_roles(u, 'x', [guard], {}, fs, True, mp.mpf(2)), (('x', u), {}))

    def test_finite_search_does_not_claim_original_coverage(self):
        old = dict(verdict=UNKNOWN, reason='old budget', witness='', domain='real', section='1.1',
                   **{'original rule': 'rule'})
        result = new_result() | dict(comparable=8, status='budget exhausted', passes=[['second', 'budget exhausted', 10, 23]])
        row = revised(old, result)
        self.assertEqual(row['verdict'], NOT_FOUND)
        self.assertEqual(row['comparable samples'], 8)
        self.assertIn('budget exhausted', row['reason'])
        row = revised(old, new_result() | dict(status='original', original='id'))
        self.assertEqual(row['verdict'], ORIGINAL)


if __name__ == '__main__':
    unittest.main()
