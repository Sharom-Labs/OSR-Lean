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
