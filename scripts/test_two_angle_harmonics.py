"""Literal closure and chart-domain regressions for Part 2 (with mpmath)."""
from collections import Counter
from fractions import Fraction
import unittest

import mpmath as mp

from check_two_angle_harmonics import numeric, rules_to_replay, run_case, unresolved
from rubi_extension_match import eval_term, freeze
from rubi_harmonic_release import OpenResidual, ReleaseReplay
from rubi_restated import term


class HarmonicsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = list(rules_to_replay())

    def test_first_power_and_zero_frequency(self):
        for source in ('Sin[a+b*x]*Csc[c+d*x]', 'Cos[a+b*x]^2*Sec[c+d*x]'):
            with self.subTest(source=source), mp.workdps(85):
                _, _, points = run_case(source, self.rules)
                self.assertEqual(points, 6)

    def test_regular_source_on_cut_has_no_direct_value(self):
        source = eval_term(freeze(term('E^(I*b*x)*Csc[c+d*x]')), {})
        result = ReleaseReplay(self.rules, Counter()).solve(source, unresolved)
        values = {'E': +mp.e, 'I': mp.j, 'b': Fraction(7, 5), 'd': 1, 'c': -mp.j}
        self.assertNotEqual(numeric(source, values, 0), 0)
        with self.assertRaisesRegex(OpenResidual, 'Gauss argument on'):
            numeric(result, values, 0)

    def test_resonance_is_not_a_terminal(self):
        source = eval_term(freeze(term('E^(-I*b*x)*Csc[c+d*x]')), {})
        result = ReleaseReplay(self.rules, Counter()).solve(source, unresolved)
        exact = {'b': 3, 'd': 1, 'c': Fraction(1, 2)}
        constants = {'E': +mp.e, 'I': mp.j}
        self.assertNotEqual(numeric(eval_term(source, exact), constants, 0), 0)
        with self.assertRaisesRegex(OpenResidual, 'nonpositive integer Gauss parameter'):
            numeric(eval_term(result, exact), constants, 0)


if __name__ == '__main__':
    unittest.main()
