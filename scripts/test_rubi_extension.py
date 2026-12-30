"""Regressions for the shared Rubi record and literal two-angle matching."""
from collections import Counter
from pathlib import Path
import tempfile
import unittest

from check_rubi_extension import ROOT, check, pattern, read_rules
from rubi_extension_match import Downvalues, eval_term, freeze
from rubi_restated import term


class LedgerTest(unittest.TestCase):
    def test_checked_record(self):
        check(ROOT)

    def test_literal_x_is_not_a_pattern_variable(self):
        with self.assertRaisesRegex(ValueError, r'use x_'):
            pattern('Int[Sin[a_.+b_.*x],x_Symbol]')

    def test_rule_needs_exactly_one_marker(self):
        header = '(* Extends Rubi Example.m; not part of released Rubi. *)\n'
        rule = 'Int[Sin[x_],x_Symbol] := -Cos[x] /; FreeQ[1,x]\n'
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            file = root / 'rubi-extension/family/extra.m'
            file.parent.mkdir(parents=True)
            file.write_text(header + rule)
            with self.assertRaisesRegex(ValueError, 'missing rule ID'):
                list(read_rules(root))
            file.write_text(header + '(* integration.rubiExtensionOne *)\n' + rule + rule)
            with self.assertRaises(ValueError):
                list(read_rules(root))


class AngleMatchTest(unittest.TestCase):
    def test_bare_powers_and_opposite_slopes(self):
        for src, dest, section in (
            ('Sec[c-b*x]*Sin[a+b*x]', 'Sin[-a-b*x]/Cos[c-b*x]', '04_07'),
            ('Cosh[c-b*x]*Tanh[a+b*x]',
             'Cosh[c-b*x]*Sinh[-a-b*x]/Cosh[-a-b*x]', '06_07'),
        ):
            # These bindings reflect the second factor in canonical order.
            with self.subTest(src=src):
                rules = [r for r in read_rules() if r.name.endswith('ReflectAndNormalize')]
                trace = Counter()
                solver = Downvalues(rules, trace)
                body = eval_term(freeze(term(src)), {})
                residual = solver.solve(body, lambda t: ('Residual', t))
                self.assertEqual(trace, {f'integration.rubiExtension{section}ReflectAndNormalize': 1})
                self.assertEqual(residual, ('Multiply', -1, ('Residual', eval_term(freeze(term(dest)), {}))))

    def test_nonfree_coefficient_does_not_trigger_preparation(self):
        # The scalar wildcard can bind x; FreeQ must reject that binding.
        rules = [r for r in read_rules() if r.name.endswith(('NormalizeHeads', 'ReflectAndNormalize'))]
        body = eval_term(freeze(term('x*Sec[c-b*x]*Sin[a+b*x]')), {})
        solver = Downvalues(rules, Counter())
        self.assertEqual(solver.solve(body, lambda t: ('Residual', t)), ('Residual', body))


if __name__ == '__main__':
    unittest.main()
