"""Literal closure and chart-domain regressions for Part 2 (with mpmath)."""
from collections import Counter
from fractions import Fraction
import unittest

import mpmath as mp

from check_two_angle_harmonics import (
    check_derivative, numeric, rules_to_replay, run_case, select_charts, unresolved,
)
from rubi_extension_match import eval_term, freeze
from rubi_extension_reciprocal import ID as RECIPROCAL_ID
from rubi_harmonic_release import OpenResidual, ReleaseReplay
from rubi_restated import term


class HarmonicsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = list(rules_to_replay())
        cls.release_only = [r for r in cls.rules if r.id != RECIPROCAL_ID]

    def test_first_power_and_zero_frequency(self):
        for source in ('Sin[a+b*x]*Csc[c+d*x]', 'Cos[a+b*x]^2*Sec[c+d*x]'):
            with self.subTest(source=source), mp.workdps(85):
                trace, _, points = run_case(source, self.rules)
                self.assertEqual(points, 6)
                self.assertNotIn(RECIPROCAL_ID, trace)

    def test_cotangent_harmonics_close_nonzero_modes_and_the_zero_mode(self):
        for source, modes in (
            ('Cot[c+d*x]*Sin[a+b*x]^2', 2),      # 74736, after the freeze
            ('Cot[c+d*x]^3*Cos[a+b*x]^2', 2),    # higher order, plus zero mode
            ('Cot[c+d*x]^3*Cos[a+b*x]^3', 4),    # odd order, no zero mode
        ):
            with self.subTest(source=source), mp.workdps(85):
                trace, _, points = run_case(source, self.rules)
                self.assertEqual(points, 6)
                self.assertEqual(trace['release:4.7.7#12'], modes)
                self.assertEqual(trace['release:4.3.1.1#3'], int(modes == 2))

    def test_regular_source_on_cut_has_no_direct_value_but_closes_on_reciprocal(self):
        for expr, phase in (
            ('E^(I*b*x)*Csc[c+d*x]', False),
            ('E^(I*b*x)*Sec[c+d*x]^2', True),
            ('Sin[a+b*x]*Csc[c+d*x]', False),  # 74589, both modes on the cut
        ):
            with self.subTest(expr=expr), mp.workdps(85):
                source = eval_term(freeze(term(expr)), {})
                values = {'E': +mp.e, 'I': mp.j, 'b': mp.sqrt(2), 'd': 1,
                          'a': mp.mpf('0.7'), 'c': (mp.pi/2 if phase else 0)-mp.j}
                released = ReleaseReplay(self.release_only, Counter()).solve(source, unresolved)
                self.assertNotEqual(numeric(source, values, 0), 0)
                with self.assertRaisesRegex(OpenResidual, 'Gauss argument on'):
                    numeric(released, values, 0)
                trace = Counter()
                result = ReleaseReplay(self.rules, trace).solve(source, unresolved)
                check_derivative(source, result, values, 0, trace)
                self.assertEqual(trace[RECIPROCAL_ID], 2 if expr.startswith('Sin[') else 1)

    def test_direct_parameter_resonance_stays_open(self):
        source = eval_term(freeze(term('E^(-I*b*x)*Csc[c+d*x]')), {})
        result = ReleaseReplay(self.rules, Counter()).solve(source, unresolved)
        for phase in (Fraction(1, 2), -1j):
            with self.subTest(phase=phase):
                values = {'E': +mp.e, 'I': mp.j, 'b': 3, 'd': 1, 'c': phase}
                self.assertNotEqual(numeric(source, values, 0), 0)
                trace = Counter()
                with self.assertRaisesRegex(OpenResidual, 'nonpositive integer Gauss parameter'):
                    numeric(select_charts(result, values, 0, trace), values, 0)
                self.assertNotIn(RECIPROCAL_ID, trace)

    def test_reciprocal_resonance_and_the_source_pole_are_excluded(self):
        source = eval_term(freeze(term('E^(I*b*x)*Csc[c+d*x]')), {})
        result = ReleaseReplay(self.rules, Counter()).solve(source, unresolved)
        values = {'E': +mp.e, 'I': mp.j, 'b': 3, 'd': 1, 'c': -mp.j}
        self.assertNotEqual(numeric(source, values, 0), 0)
        with self.assertRaisesRegex(OpenResidual, 'reciprocal chart domain'):
            check_derivative(source, result, values, 0, Counter())
        with self.assertRaisesRegex(OpenResidual, 'source pole'):
            check_derivative(source, result, values | {'b': Fraction(7, 5), 'c': 0}, 0, Counter())


if __name__ == '__main__':
    unittest.main()
