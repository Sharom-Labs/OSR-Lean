#!/usr/bin/env python3
"""Small Rubi rule and export records for the dashboard pipeline."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from rubi_status import codes, exponents, inventory, project_summary, record_status, rule_lists, status_page


class RubiStatusTests(unittest.TestCase):
    def test_sections_sort_numerically(self):
        sections = ["1 Algebra/1.1.11 Eleven", "1 Algebra/1.1.2 Two"]
        self.assertEqual(sorted(sections, key=codes.section_key), sections[::-1])

    def test_symbolic_power_does_not_count_as_literal_integer(self):
        power = {"kind": "OMA", "applicant": {"kind": "OMS", "cd": "arith1", "name": "power"},
                 "arguments": [{"kind": "OMV", "name": "x"}, {"kind": "OMV", "name": "p"}]}
        self.assertEqual(exponents.exponent_class({"pattern": power}), "free")

    def test_compact_preserves_alternate_locations(self):
        row = {"locs": [("r", "first", 2), ("l", "second", 3)], "R": "p", "C": "u", "recs": []}
        self.assertEqual(inventory.compact(row, {"first": 0, "second": 1}),
                         {"s": 0, "n": 2, "R": "p", "C": "u", "a": [["l", 1, 3]]})

    def test_issue_title_names_the_chapter_and_rule_count(self):
        self.assertEqual(project_summary.issue_title({"num": 1, "title": "Algebra", "rubi": {"total": 1234}}),
                         "Chapter 1: Algebra (1,234 rules)")

    def test_extension_name_reads_verification_without_requiring_every_record_to_have_it(self):
        payload = {"records": [{"verification": []}, {"verification": [{"extension": "fractional"}]}]}
        self.assertEqual(record_status.extension_name(payload), "fractional")

    def test_canonical_rules_ignore_commutative_factor_order(self):
        first = rule_lists.canonical_rule("Int[Multiply[2,x_],x_]", "True", "Power[x,2]")
        other = rule_lists.canonical_rule("Int[Multiply[x_,2],x_]", "True", "Power[x,2]")
        self.assertEqual(first, other)

    def test_integer_only_proofs_are_counted_separately(self):
        counts = {"p": 3, "pv": 1, "i": 2, "iv": 1, "u": 4}
        self.assertEqual(status_page.proved(counts), 4)
        self.assertEqual(status_page.integer_only(counts), 3)


if __name__ == "__main__":
    unittest.main()
