#!/usr/bin/env python3
"""Small terms that need the further Rubi readings."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from rubi_readings import Readings


class FurtherReadingsTests(unittest.TestCase):
    def reading(self, result, pattern="u_", conditions=(), key="example"):
        return Readings(["Int", pattern, "x_"], conditions, result, "x", ValueError, key)

    def test_wildcard_depends_on_x_unless_bound_as_a_constant(self):
        self.assertTrue(self.reading("u").moving("u"))
        self.assertFalse(self.reading("u", conditions=[["FreeQ", ["List", "u"], "x"]]).moving("u"))

    def test_factorial_reads_as_gamma(self):
        r = self.reading(["Factorial", "u"])
        r.terms()
        self.assertEqual(r.R, ["Gamma", ["Add", "u", 1]])

    def test_missing_freeq_is_added_for_the_known_rule(self):
        r = self.reading("p", pattern="p_", key="4.5.9 #25")
        r.missing_freeq()
        self.assertEqual(r.cs, [["FreeQ", ["List", "p"], "x"]])

    def test_polylog_argument_adds_a_derivative_requirement(self):
        r = self.reading(["PolyLog", 2, "u"], conditions=[["EqQ", ["Add", ["Power", "u", 2], -1], 0]])
        r.polylog_argument()
        self.assertIn(["DifferentiableQ", "u"], r.cs)

    def test_replace_all_reads_the_wildcard_at_the_substituted_value(self):
        r = self.reading(["ReplaceAll", "u", ["Rule", "x", 2]])
        r.substituted_wildcards()
        self.assertEqual(r.R, ["u", 2])
        self.assertEqual(r.functions, {"u"})

    def test_sign_is_read_as_the_term_divided_by_its_absolute_value(self):
        r = self.reading(["Sign", "u"])
        r.absolute()
        self.assertEqual(r.R, ["Multiply", "u", ["Power", ["Abs", "u"], -1]])


if __name__ == "__main__":
    unittest.main()
