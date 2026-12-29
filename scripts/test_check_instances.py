"""The instance search must not report success without the requested proof."""
from contextlib import redirect_stderr
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

import check_instances


class CheckInstancesInputTests(TestCase):
    def test_missing_export_names_rule_file_and_recovery_command(self):
        rule = "integration.example"
        with TemporaryDirectory() as directory, redirect_stderr(StringIO()) as error:
            with self.assertRaisesRegex(SystemExit, "2"):
                check_instances.main([directory, "--rule", rule])
            self.assertIn(str(Path(directory) / "integration.osr.json"), error.getvalue())
            self.assertIn(rule, error.getvalue())
            self.assertIn(f"just export {directory}", error.getvalue())

    def test_rule_without_exported_proof_cannot_pass_a_targeted_check(self):
        rule = "integration.example"
        with TemporaryDirectory() as directory, redirect_stderr(StringIO()) as error:
            (Path(directory) / "integration.osr.json").write_text('{"rules": []}', encoding="utf-8")
            (Path(directory) / "integration.fractional_powers.json").write_text(
                '{"records": []}', encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "2"):
                check_instances.main([directory, "--rule", rule])
            self.assertIn(rule, error.getvalue())
            self.assertIn("just verify-changed origin/main", error.getvalue())
