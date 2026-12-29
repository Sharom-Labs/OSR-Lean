#!/usr/bin/env python3
"""Small inputs and compatibility examples for Rubi state generation."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import state_rubi_rules as state
from rubi_state import (
    bindings, boolean_tests, condition_terms, convert_terms, expressions, findings,
    generate, lean_files, lean_terms, plan, range_data, range_notes, read_rules, rule_translation, terms,
)

SOURCE = ("Int[x_, x_Symbol]", "True", "Multiply[Power[x, 2], Power[2, -1]]")
X = ("var", "x")


class TranslationTests(unittest.TestCase):
    def test_local_binding_is_substituted_before_conversion(self):
        result = ["With", ["List", ["Set", "z", ["Power", "x", 2]]], ["Add", "z", 1]]
        self.assertEqual(bindings.flatten_locals(result, terms.Ctx("x"), [], []),
                         ["Add", ["Power", "x", 2], 1])

    def test_double_negation_in_a_condition(self):
        c = ["EqQ", "a", 0]
        st = boolean_tests.CondState()
        self.assertEqual(boolean_tests.cnf([["Not", ["Not", c]]], st), [[c]])

    def test_polynomial_identity_compares_coefficients(self):
        self.assertEqual(condition_terms.poly_coeffs(("pow", X, ("int", 2)), "x"),
                         [("int", 0), ("int", 0), ("int", 1)])

    def test_convert_a_literal_power(self):
        self.assertEqual(convert_terms.conv(["Power", "x", 2], terms.Ctx("x"), False),
                         ("pow", X, ("int", 2)))

    def test_power_keeps_base_and_exponent_as_free_variables(self):
        self.assertEqual(expressions.expr_vars(("pow", X, ("var", "p"))), ["x", "p"])

    def test_findings_credit_the_vendored_rule_list(self):
        rule = rule_translation.translate(*SOURCE)
        self.assertIn("vendored rule list", findings.findings(rule)[0])

    def test_rubi_program_has_no_claim_about_particular_functions(self):
        explanation = generate.unsupported_reason(state.Unsupported("IntSum"))
        self.assertIn("no claim about particular functions", explanation)

    def test_lean_output_quotes_a_variable_name(self):
        self.assertEqual(lean_terms.lean_expr(("var", 'a"b')), r'(.var "a\"b")')

    def test_new_file_name_does_not_replace_an_existing_unit(self):
        row = plan.Row({"sections": [{"path": "1 Algebra/1.1 Linear"}]}, 0,
                       {"s": 0, "n": 3, "R": "ns", "C": "ns"})
        row.number = 3
        self.assertEqual(lean_files.file_name("Stated", [row], {"StatedRule003"}), "StatedRule003Part2")

    def test_rule_source_tsv_maps_a_release_location_to_its_terms(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "rules.tsv"
            p.write_text("section\trule\trubi_version\tpattern\tconditions\tresult\n"
                         "1.1 Linear\t4\tlist\tp\tc\tr\n", encoding="utf-8")
            self.assertEqual(plan.load_tsv_index(p)["1.1 Linear", 4], ("list", "p", "c", "r"))

    def test_rubi_power_rule_is_read_without_a_residual_integral(self):
        d = read_rules.translate_rule(SOURCE, "rubi:1.1 Linear:1")
        self.assertEqual(d["body"], X)
        self.assertEqual(d["integrals"], [])

    def test_actual_pattern_and_result_are_kept_separate(self):
        d = rule_translation.translate(*SOURCE)
        self.assertEqual(d["body"], X)
        self.assertNotEqual(d["result"], X)

    def test_declaring_a_new_hole_keeps_its_substitution_point(self):
        ctx = terms.Ctx("x")
        self.assertEqual(ctx.hole(X, ("int", 1)), ("var", "I1"))
        self.assertEqual(ctx.substs, [("I1", ("int", 1))])

    def test_known_domain_head_has_meanings_in_both_domains(self):
        self.assertEqual(state.HEADS["osr1#defined_near"],
                         ("OSR.Heads.definedNear", "OSR.Heads.DomainConditions", ("real", "complex")))


class RangeTests(unittest.TestCase):
    def test_a_range_can_have_more_than_one_finding(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "ranges.tsv"
            p.write_text("# test table\nr\tall\t-\t-\t-\tNo tests needed.\n"
                         "r\t*\t-\texact\t-\tNo exception.\n", encoding="utf-8")
            self.assertEqual([row[0] for row in range_data.load_ranges(p)["r"]], ["all", "*"])

    def test_sufficient_does_not_claim_necessity(self):
        notes = range_notes.range_notes([("*", "-", "sufficient", "-", "Some parameters not examined.")], "", False)
        self.assertIn("not known to be necessary", notes[0])

    def test_maintainer_can_replace_the_range_table_and_intercept_validation(self):
        rule = "integration.rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion"
        layout = [row for row in state.load_layout() if row[0] == rule]
        self.assertTrue(layout)
        with patch.object(state, "RANGES", {rule: state.RANGES[rule]}), patch.object(
                state, "check_added", wraps=state.check_added) as check:
            state.ranged_files({}, layout)
        self.assertEqual(check.call_args.args[0], rule)


class DomainTablesTests(unittest.TestCase):
    def test_written_exclusions_distinguish_cuts_from_isolated_points(self):
        linear = "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:"
        cases = (
            (linear + "28", "Add[1, Multiply[Multiply[d, x], Power[c, -1]]]"),
            (linear + "34", "Multiply[k[a, b], Add[a, Multiply[b, x]]]"),
            ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:92",
             "Add[Multiply[c, e], Multiply[Multiply[d, f], Power[x, 2]]]"),
            ("rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:12", "x"),
            ("rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:10", "x"),
            ("rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:34",
             "Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]"),
            ("rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:156",
             "Add[f, Multiply[g, Power[x, 2]]]"),
        )
        for legacy, cut in cases:
            with self.subTest(legacy=legacy):
                self.assertIn(cut, state.BRANCH_CUTS[legacy][1])
        quartic = (f"rubi@{state.RELEASE}:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/"
                   "1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:29")
        self.assertEqual(state.EXCLUDED_POINTS[quartic][0], ["x"])

    def test_elliptic_pi_keeps_three_different_kernel_cuts(self):
        legacy = "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:33"
        cuts = state.BRANCH_CUTS[legacy][1]
        self.assertEqual(len(set(cuts)), 3)


if __name__ == "__main__":
    unittest.main()
