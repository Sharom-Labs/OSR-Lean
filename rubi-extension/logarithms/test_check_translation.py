"""Regression tests for the written pattern reader."""

import unittest

from check_translation import pattern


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


if __name__ == '__main__':
    unittest.main()
