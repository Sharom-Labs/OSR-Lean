"""End-to-end regressions for the written signed Lambert W chart rules."""
from pathlib import Path
import unittest

import mpmath as mp

from check_lambert_w_extension import check_case
from check_rubi_extension import ROOT, WrittenRule, declarations, check_lambert, read_rules
from rubi_extension_lambert import FILE, NS, check_rubi
from rubi_restated import term


class LambertRuleTest(unittest.TestCase):
    def test_corpus_examples(self):
        for i, integrand, terminal in (
            (92607, '(1+ProductLog[a*x^2])^(-1)', 'OrdinaryMoment'),
            (92586, 'x^(-1-n*(1+p))*(c*ProductLog[a*x^n])^p', 'NegativeMomentStep'),
        ):
            with self.subTest(case=i), mp.workdps(65):
                result = check_case(dict(id=i, integrand=integrand))
                self.assertGreaterEqual(result['points'], 8)
                self.assertTrue(any(key.endswith(terminal) for key in result['routes']))
                if i == 92586:
                    self.assertTrue(any(key.endswith('LogarithmicMoment') for key in result['routes']))
                    self.assertFalse(any(key.endswith('OrdinaryMoment') for key in result['routes']))

    def test_translation_rejects_wrong_parameter_or_missing_resonance_guard(self):
        r = next(r for r in read_rules() if r.path.name == FILE and r.id.endswith('OrdinaryMoment'))
        check_rubi(r)
        for change in (
            'With[{s=k+1},x^s/s*HypergeometricPFQ[{s},{1+s},r*x]]',
            'With[{s=k+1},x^s/s*HypergeometricPFQ[{s},{s},r*x]]',
        ):
            with self.assertRaisesRegex(ValueError, 'result differs'):
                check_rubi(WrittenRule(r.id, Path(r.path), r.pattern, term(change), r.guards))

    def test_translation_requires_the_matching_domain_kernel(self):
        r = next(r for r in read_rules() if r.path.name == FILE and r.id.endswith('OrdinaryMoment'))
        idx = declarations(ROOT)
        names = dict(lean_real=NS + 'ordinary_moment_holds_real', lean_complex=NS + 'ordinary_moment_holds_complex')
        check_lambert(idx, r, names)
        with self.assertRaisesRegex(ValueError, 'expected the real Lambert W kernel'):
            check_lambert(idx, r, names | {'lean_real': names['lean_complex']})

    def test_resonant_specializations_use_explicit_alternatives(self):
        from check_lambert_w_extension import evaluate, select
        from rubi_extension_match import WrittenConditionExcluded
        from rubi_extension_match import freeze
        body = freeze(term('x^m/ProductLog[a*x^n]^2'))
        generic = select(body, 1)
        with mp.workdps(45):
            env = dict(a=mp.mpf('0.2'), x=mp.mpf('0.9'), m=3, n=2)
            with self.assertRaisesRegex(WrittenConditionExcluded, 'written condition'):
                evaluate(generic.expr, env)  # q=0, excluded from the ordinary terminal
            specialized = select(body, 1, {'m': 3, 'n': 2})
            self.assertTrue(any(a.endswith('LogarithmicMoment') for a in specialized.rules))
            self.assertIn('release:2.3#1', specialized.rules)
            self.assertTrue(mp.isfinite(evaluate(specialized.expr, env)))

    def test_released_elementary_source_precedes_the_fallback(self):
        from check_lambert_w_extension import check_derivative, select
        from rubi_extension_match import freeze
        body = freeze(term('ProductLog[a*x^n]^2/(x*(d+d*ProductLog[a*x^n]))'))
        for sign in (1, -1):
            result = select(body, sign)
            self.assertEqual(result.rules, ('release:8.9#35',))
            with mp.workdps(55):
                check_derivative(body, result, dict(a=sign * mp.mpf('0.1'), x=mp.mpf('0.9'), n=2, d=3))


    def test_probe_redispatches_exact_resonance_but_not_a_wrong_chart(self):
        from check_lambert_w_extension import check_probe, select
        from rubi_extension_match import WrittenConditionExcluded, freeze
        body = freeze(term('x^m/(d+d*ProductLog[a/x])'))
        exact = {'m': 4}
        with mp.workdps(65):
            for sign in (1, -1):
                result = select(body, sign)
                env = dict(a=sign * mp.mpf('0.1'), x=mp.mpf('0.9'), m=4, d=2)
                _, alternative = check_probe(body, result, sign, env, exact)
                self.assertEqual(sum(k.endswith('NegativeMomentStep') for k in alternative.rules), 5)
                self.assertTrue(any(k.endswith('LogarithmicMoment') for k in alternative.rules))
                with self.assertRaises(WrittenConditionExcluded):
                    check_probe(body, result, sign, env, {})
                with self.assertRaises(WrittenConditionExcluded):
                    check_probe(body, result, sign, env | {'a': -env['a']}, exact)
