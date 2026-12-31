"""Regression tests for the written pattern reader."""

import re
import unittest

from check_translation import expected_signature, pattern

import check_rubi_extension as common
from names.lean_source import signature, signature_end


class PatternTests(unittest.TestCase):
    def test_reciprocal_uses_the_matched_variable(self):
        self.assertEqual(
            pattern('Int[(1+x_^2)/x_,x_Symbol]'),
            ['Int', ['Multiply', ['Add', 1, ['Power', 'x_', 2]], ['Power', 'x_', -1]], 'x'],
        )

    def test_bare_integration_variable_is_rejected(self):
        for integrand in ('x^(-1)*(1+x_^2)', '1/(x*Sqrt[1+x_^2])', 'x[x_]'):
            with self.subTest(integrand=integrand):
                with self.assertRaisesRegex(ValueError, 'pattern blank'):
                    pattern(f'Int[{integrand},x_Symbol]')


    def test_affine_terminal_leaves_monomial_log_with_release(self):
        from check_released_overlaps import normal
        from rubi_extension_match import eval_term, freeze, match
        from rubi_restated import term

        rule = next(r for r in common.read_rules() if r.name == 'rubiExtension03_04AffineLogAtZero')
        lhs = freeze(rule.pattern[1])
        monomial = normal(freeze(term('Log[c*x]/x')))
        affine = normal(freeze(term('Log[1+x]/x')))
        self.assertFalse(list(match(lhs, monomial, {'x': 'x'})))
        self.assertTrue(any(eval_term(freeze(rule.guards), env) is True
                            for env in match(lhs, affine, {'x': 'x'})))


class CommonReaderTests(unittest.TestCase):
    def test_logarithm_statements_from_common_rule_data(self):
        rows = common.ledger(common.ROOT)
        index = common.declarations(common.ROOT)
        keys = {key for key in rows if key.startswith('integration.rubiExtension03_')}
        seen = set()
        for rule in common.read_rules(common.ROOT):
            if rule.id not in keys:
                continue
            seen.add(rule.id)
            d = common.translate_rule(rule, pattern_domain=True)
            row = rows[rule.id]
            base = 'OSR.RubiExtension.Logarithms.' + rule.name
            fields = common.fields_of(*index[base])
            for key, value in {'id': common.lean_str(rule.id), **common.translated_fields(d)}.items():
                with self.subTest(rule=rule.id, field=key):
                    actual = fields.get(key, '[]' if key == 'substs' else '')
                    self.assertEqual(common.compact(actual), common.compact(value))
            self.assertEqual(fields.get('excluded', '[]'), '[]')
            source, decl = index[base + '.heads']
            rhs = re.match(r':=\s*(\[[^\]]*\])', source.text[signature_end(source, decl):])
            self.assertIsNotNone(rhs, rule.id)
            self.assertEqual(common.compact(rhs[1]),
                             common.compact(common.bracket(common.HEADS[h][0] for h in d['heads'])))
            for dom in ('real', 'complex'):
                with self.subTest(rule=rule.id, domain=dom):
                    expected = expected_signature(rule.id, d, dom)
                    if expected is None:
                        self.assertEqual(row['lean_' + dom], '')
                        continue
                    source, decl = index[row['lean_' + dom]]
                    self.assertEqual(decl.kind, 'theorem')
                    self.assertEqual(decl.short, expected[0])
                    self.assertEqual(common.compact(signature(source, decl)), common.compact(expected[1]))
        self.assertTrue(keys)
        self.assertEqual(keys, seen)


if __name__ == '__main__':
    unittest.main()
