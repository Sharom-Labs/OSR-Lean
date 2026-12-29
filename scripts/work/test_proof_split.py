#!/usr/bin/env python3
"""Small proof-file splitting examples, without building Lean."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proof_split import group_rules, imports, plan, render, source, write


class ProofSplitTests(unittest.TestCase):
    def test_source_finds_references_inside_a_namespace(self):
        file = source.read("namespace Demo\n\ndef one : Nat := 1\n\ndef two : Nat := one + 1\n\nend Demo\n")
        one, two = file.declarations
        self.assertEqual(file.items[two].name, "Demo.two")
        self.assertEqual(source.uses(file)[two], {one})

    def test_rule_groups_keep_variants_with_their_rule(self):
        file = source.read("def rubi01_01Rule001Base := 1\n\ndef rubi01_01Rule001Variant := 2\n"
                           "\ndef rubi01_01Rule002Base := 3\n")
        first, variant, second = file.declarations
        groups, shared = group_rules.groups(file, source.uses(file), set())
        self.assertEqual(groups, {(0, 1): {first, variant}, (0, 2): {second}})
        self.assertEqual(shared, {})

    def test_layout_uses_the_proof_column_for_proof_files(self):
        table = "id\tsection\tOSR.Stated\tOSR.Proofs\tdecl\ttheorem\n"
        self.assertEqual(plan.rows_of("OSR.Proofs", table)[0][-1], "theorem")
        self.assertEqual(plan.rows_of("OSR.OtherProofs", table), [])

    def test_render_wraps_the_selected_declaration_in_its_namespace(self):
        file = source.read("namespace Demo\n\ndef one : Nat := 1\n\ndef two : Nat := 2\n\nend Demo\n")
        part = render.Part("One", {file.declarations[0]})
        self.assertEqual(render.render(file, [part], part).strip(),
                         "namespace Demo\n\ndef one : Nat := 1\n\nend Demo")

    def test_replace_file_reference_keeps_claims_for_both_parts(self):
        with tempfile.TemporaryDirectory() as d:
            table = Path(d) / "claims.tsv"
            table.write_text("agent\told\tclaim\nagent\tother\tclaim\n", encoding="utf-8")
            write.repeat(table, 1, "old", ["one", "two"])
            self.assertEqual(table.read_text(encoding="utf-8"),
                             "agent\tone\tclaim\nagent\ttwo\tclaim\nagent\tother\tclaim\n")

    def test_loial_failure_reports_the_rejected_module(self):
        result = subprocess.CompletedProcess([], 1, stdout='{"ok":false,"unfinished":[{"module":"OSR.Bad",'
                                             '"status":"rejected","messages":[{"severity":"error",'
                                             '"data":"unknown name"}],"reason":"rejected"}]}')
        with patch("subprocess.run", return_value=result):
            self.assertEqual(imports.loial([Path("OSR/Bad.lean")], 1), (False, {"OSR.Bad": "unknown name"}))


if __name__ == "__main__":
    unittest.main()
