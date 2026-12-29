"""Written range metadata validates the declaration without using the rewrite parser."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from rubi_state.range_files import WrittenRules


RULE = "integration.Variant"
ROW = [RULE, "1", "OSR.Stated", "OSR.Proofs", "OSR.Rubi.Variant", ""]
PARENT = ["integration.Parent", "1", "OSR.Stated", "OSR.Stated", "OSR.Rubi.Parent", ""]
WRITTEN = ("written", "NeQ[b, 0]", "sufficient", "-", "The divisor must have a value.")
GUARD = '[.ne (.var "b") (.int 0)]'
BASE = f'''def Parent : CalculusRule where
  legacyId := some "rubi:example:1"
  conditions := {GUARD}
'''
DIRECT = f'''def Variant : CalculusRule where
  conditions := {GUARD}
  legacyId := some "rubi:example:1"
'''


class TestWrittenRanges(unittest.TestCase):
    def check_variant(self, code, *, rows=(WRITTEN,), finding="strengthened: A guard.",
                      parent=True, extra_source="", helper_source=""):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "OSR").mkdir()
            def wrap(text):
                return f"namespace OSR.Rubi\n\n{text}\nend OSR.Rubi\n"

            (root / "OSR/Stated.lean").write_text(wrap(BASE + extra_source), encoding="utf-8")
            (root / "OSR/Proofs.lean").write_text("import OSR.Helper\n\n" + wrap(code), encoding="utf-8")
            (root / "OSR/Helper.lean").write_text(wrap(helper_source), encoding="utf-8")
            layout = {RULE: ROW}
            if parent:
                layout[PARENT[0]] = PARENT
            with patch("rubi_state.range_files.ROOT", root):
                WrittenRules(layout).validate(ROW, rows, [finding])

    def test_written_constructor_forms(self):
        for code in (
            DIRECT,
            f'''@[expose] noncomputable def Variant : CalculusRule :=
  {{ conditions := {GUARD}, legacyId := some "rubi:example:1" }}''',
            f'''@[expose]
noncomputable def Variant : CalculusRule :=
  let g := {GUARD}
  {{ Parent with conditions := g, result := .var "x" }}''',
            '''def Variant : CalculusRule :=
  { Parent with result := .var "x" }''',
        ):
            with self.subTest(code=code):
                self.check_variant(code)

    def test_helper_built_variants(self):
        helper = f'''def withGuard (r : CalculusRule) : CalculusRule :=
  {{ r with conditions := {GUARD} }}
'''
        for construction in ("withGuard Parent", '{ withGuard Parent with result := .var "x" }'):
            with self.subTest(construction=construction):
                self.check_variant(f"def Variant : CalculusRule := {construction}\n", helper_source=helper)

    def test_written_finding_kinds(self):
        for kind in ("strengthened", "corrected", "result"):
            with self.subTest(kind=kind):
                self.check_variant(DIRECT, finding=f"{kind}: Document the written chart.")
        with self.assertRaisesRegex(ValueError, RULE + r": missing variant finding"):
            self.check_variant(DIRECT, finding="range: No variant explanation.")

    def test_missing_declaration(self):
        with self.assertRaisesRegex(ValueError, RULE + r": expected one .* found 0"):
            self.check_variant(DIRECT.replace("Variant : CalculusRule", "Variant : Nat"))

    def test_duplicate_declaration(self):
        with self.assertRaisesRegex(ValueError, RULE + r": expected one .* found 2"):
            self.check_variant(DIRECT, extra_source=DIRECT)

    def test_empty_conditions_override_parent_conditions(self):
        with self.assertRaisesRegex(ValueError, RULE + r": missing nonempty conditions"):
            self.check_variant('def Variant : CalculusRule := { Parent with conditions := [ ] }')

    def test_does_not_read_conditions_from_comment_or_next_declaration(self):
        code = '''def Variant : CalculusRule where
  -- conditions := [.ne (.var "b") (.int 0)]
  legacyId := some "rubi:example:1"
''' + DIRECT.replace("Variant", "Next")
        with self.assertRaisesRegex(ValueError, RULE + r": missing nonempty conditions"):
            self.check_variant(code)

    def test_requires_a_reason(self):
        missing_reason = (*WRITTEN[:-1], "  ")
        with self.assertRaisesRegex(ValueError, RULE + r": .*a condition and a reason"):
            self.check_variant(DIRECT, rows=(missing_reason,))

    def test_requires_a_condition(self):
        with self.assertRaisesRegex(ValueError, RULE + r": .*a condition and a reason"):
            self.check_variant(DIRECT, rows=(("written", "-", *WRITTEN[2:]),))

    def test_requires_registered_parent(self):
        with self.assertRaisesRegex(ValueError, RULE + r": missing legacyId or registered parent"):
            self.check_variant(f"def Variant : CalculusRule := {{ Parent with conditions := {GUARD} }}",
                               parent=False)

    def test_rejects_mixed_rows(self):
        with self.assertRaisesRegex(ValueError, RULE + r": all rows must be written"):
            self.check_variant(DIRECT, rows=(WRITTEN, ("all", *WRITTEN[1:])))


if __name__ == "__main__":
    unittest.main()
