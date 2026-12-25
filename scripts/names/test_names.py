#!/usr/bin/env python3
"""Tests of the names: `test_names.py`; with `--lean`, also the check of compiled declarations (needs Mathlib)."""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import check  # noqa: E402
import code_edits  # noqa: E402
import rename  # noqa: E402
import rule_names  # noqa: E402
import style  # noqa: E402

LEAN = "--lean" in sys.argv
KNOWN = style.constants(["HasDerivAt", "ContDiffAt", "LEFoo", "toInt?", "CalculusRule", "rubi01_01Rule002XPower"])

RIGHT = [("theorem", "hasDerivAt_sin"), ("theorem", "leFoo_trans"), ("theorem", "toInt?_eq"), ("theorem", "mem_Ioo_iff"),
         ("theorem", "eval_mul'"), ("theorem", "rubi01_01Rule002XPower_holds_real"), ("type", "CalculusRule"),
         ("type", "OMSymbol"), ("value", "halfAngle"), ("value", "rubi01_01Rule002XPower"), ("value", "toInt?"),
         ("space", "Section01_01_02Y"), ("space", "ProofsRules001To020")]
WRONG = [("theorem", "HasDerivAt_sin"), ("theorem", "hasDerivat_sin"), ("theorem", "evalMul"), ("theorem", "sin_Cos"),
         ("theorem", "sin__cos"), ("theorem", "sin_"), ("theorem", "rubi01_01Rule003_holds_real"),
         ("type", "calculusRule"), ("type", "Calculus_Rule"), ("value", "HalfAngle"), ("value", "half_angle"),
         ("value", "rubi01_01Rule002XPower_nondegenerate"), ("space", "toolkit"), ("space", "Proofs_Part2"),
         ("space", "S1_1_a")]

BAD_FILE = """namespace OSR.toolkit
theorem HasDerivAt_sin : True := trivial
structure badType where
  n : Nat
def is_Closed : Prop := True
def lowerProposition (n : Nat) : Prop := n = n
def Upper_value : List Nat := []
noncomputable def half_angle : ℝ := 0
end OSR.toolkit
"""
BAD_NAMES = ["HasDerivAt_sin", "badType", "is_Closed", "lowerProposition", "Upper_value", "half_angle"]


class Style(unittest.TestCase):
    def test_right(self):
        for kind, name in RIGHT:
            self.assertIsNone(style.problem(kind, name, KNOWN), name)

    def test_wrong(self):
        for kind, name in WRONG:
            self.assertIsNotNone(style.problem(kind, name, KNOWN), name)


class Text(unittest.TestCase):
    def test_wrong(self):
        found = "\n".join(p for _, p in check.text_problems("OSR/bad_folder/Good.lean", BAD_FILE))
        self.assertIn("bad_folder", found)
        for name in BAD_NAMES:
            self.assertIn(f"{name}:", found)

    def test_right(self):
        good = "namespace OSR.Toolkit\n/-- not theorem Bad_Name : True -/\ntheorem sin_cos : True := trivial\nend OSR.Toolkit\n"
        self.assertEqual(check.text_problems("OSR/Toolkit/Good.lean", good), [])


class IsolatedNames(unittest.TestCase):
    def test_namespace_named_after_a_rule_in_another_module(self):
        """A witness may use a real rule's namespace but not a misspelling or an unrelated rule's name."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "OSR").mkdir()
            (root / "OSR/Rules.lean").write_text("def OSR.Rubi.someRule : Nat := 1\n", encoding="utf-8")
            names = ("OSR.Rubi.someRule", "OSR.Rubi.someRuIe", "OSR.Other.someRule")
            messages = [f"CheckNames.lean:{i}:0: error: {name}.witness: the namespace {name} "
                        "is not in PascalCase, and there is no declaration with that name"
                        for i, name in enumerate(names, start=1)]
            self.assertEqual(check.wrong("\n".join(messages), lambda: check.anywhere(root)), messages[1:])


class RuleNames(unittest.TestCase):
    def test_variant(self):
        base = "rubi01_01Rule002XPowerReduction"
        names = {base, "rubi01_01Rule002XPowerReductionNondegenerate", "rubi01_01Rule002XPowerReductionist"}
        self.assertEqual(rule_names.variant_of(base + "Nondegenerate", names), base)
        self.assertIsNone(rule_names.variant_of(base + "ist", names))
        self.assertIsNone(rule_names.variant_of(base, names))


class Edits(unittest.TestCase):
    def test_hunks(self):
        diff = "diff --git a/f b/f\n--- a/f\n+++ b/f\n@@ -1,2 +1,2 @@\n a\n-b\n+c\n@@ -9 +9 @@\n-x\n+y\n"
        self.assertEqual(list(code_edits.hunks(diff)), [("f", "a\nb\n", "a\nc\n"), ("f", "x\n", "y\n")])

    def test_twice(self):
        for old, new in (("a\nb\n", "a\nx\nb\n"), ("a\nb\n", "a\nx\n"), ("a\nx\nb\n", "a\nb\n")):
            once = code_edits.applied(old, old, new)
            self.assertEqual((once, code_edits.applied(once, old, new)), (new, new))
        added = "a\nb\n", "a\nb\nx\n"
        self.assertEqual(code_edits.applied(code_edits.applied(added[0], *added), *added), added[1])
        self.assertIsNone(code_edits.applied("c\n", "a\n", "b\n"))


class Rename(unittest.TestCase):
    def test_not_imported(self):
        """An old name of a file that this one does not import, in an alternative that then never applies: it is renamed,
        and `--check` finds it."""
        old, new = "OSR.Rubi.S1_1.near", "OSR.Rubi.Section01_01.eventually_ne_zero"
        with tempfile.TemporaryDirectory() as d:
            root, tables = Path(d) / "checkout", Path(d) / "names"
            (root / "OSR").mkdir(parents=True), tables.mkdir()
            for f in ("rule-ids", "files", "namespaces", "fields"):
                (tables / f"{f}.tsv").write_text("", encoding="utf-8")
            (tables / "declarations.tsv").write_text(f"old\tnew\tnote\n{old}\t{new}\t\n", encoding="utf-8")
            (root / "OSR/A.lean").write_text("theorem OSR.Rubi.S1_1.near : True := trivial\n", encoding="utf-8")
            text = f"theorem OSR.t : True := by first | exact _root_.{old} | trivial\n"
            (root / "OSR/B.lean").write_text(text, encoding="utf-8")
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            t = rename.Tables(tables)
            self.assertTrue(any("B.lean" in x for x in rename.left(root, t)))
            c = rename.Checkout(root, t)
            self.assertIn(f"_root_.{new} ", rename.Edit(c, "OSR/B.lean").run())

    def test_root(self):
        """`def _root_.A.b` does not open `A`, so another name of `A` is written in full there."""
        rows = {"OSR.L.H.repo": "OSR.T.repository", "OSR.L.H.both": "OSR.T.repositories"}
        with tempfile.TemporaryDirectory() as d:
            root, tables = Path(d) / "checkout", Path(d) / "names"
            (root / "OSR").mkdir(parents=True), tables.mkdir()
            for f in ("rule-ids", "files", "namespaces", "fields"):
                (tables / f"{f}.tsv").write_text("", encoding="utf-8")
            (tables / "declarations.tsv").write_text(
                "old\tnew\tnote\n" + "".join(f"{a}\t{b}\t\n" for a, b in rows.items()), encoding="utf-8")
            (root / "OSR/A.lean").write_text(
                "namespace OSR.L\ndef H.repo : Nat := 1\ndef H.both : Nat := repo + repo\nend OSR.L\n", encoding="utf-8")
            c = rename.Checkout(root, rename.Tables(tables))
            self.assertIn("def _root_.OSR.T.repositories : Nat := T.repository + T.repository", rename.Edit(c, "OSR/A.lean").run())

    def test_open_some(self):
        """`open A (b)` opens nothing else of `A`."""
        with tempfile.TemporaryDirectory() as d:
            root, tables = Path(d) / "checkout", Path(d) / "names"
            (root / "OSR").mkdir(parents=True), tables.mkdir()
            for f in ("rule-ids", "files", "namespaces", "fields"):
                (tables / f"{f}.tsv").write_text("", encoding="utf-8")
            (tables / "declarations.tsv").write_text("old\tnew\tnote\nOSR.D.strip\tOSR.D.trim\t\nOSR.D.ax\tOSR.D.ax\t\n", encoding="utf-8")
            (root / "OSR/A.lean").write_text(
                "def OSR.D.strip : Nat := 1\ndef OSR.D.ax : Nat := 1\nopen OSR.D (ax)\ndef x : Nat := OSR.D.strip + ax\n", encoding="utf-8")
            out = rename.Edit(rename.Checkout(root, rename.Tables(tables)), "OSR/A.lean").run()
            self.assertIn("OSR.D.trim + ", out)

    def test_fields_and_arguments(self):
        """Lean gives a structure that extends `Laws` the field `toLaws`; `(Laws := …)` is an argument."""
        with tempfile.TemporaryDirectory() as d:
            root, tables = Path(d) / "checkout", Path(d) / "names"
            (root / "OSR").mkdir(parents=True), tables.mkdir()
            for f in ("rule-ids", "files", "namespaces", "fields"):
                (tables / f"{f}.tsv").write_text("", encoding="utf-8")
            (tables / "declarations.tsv").write_text("old\tnew\tnote\nOSR.Laws\tOSR.FieldLaws\t\nOSR.Near\tOSR.Near\t\n", encoding="utf-8")
            (root / "OSR/A.lean").write_text(
                "structure OSR.Laws where\n  a : Nat\n\nstructure OSR.Near extends OSR.Laws where\n  b : Nat\n\n"
                "def OSR.x (n : OSR.Near) : OSR.Near := { toLaws := n.toLaws, b := n.toLaws.a }\n"
                "def OSR.y (Laws : Nat) : Nat := Laws\nnamespace OSR\ndef z : Nat := y (Laws := 2)\nend OSR\n", encoding="utf-8")
            out = rename.Edit(rename.Checkout(root, rename.Tables(tables)), "OSR/A.lean").run()
            self.assertIn("{ toFieldLaws := n.toFieldLaws, b := n.toFieldLaws.a }", out)
            self.assertIn("y (Laws := 2)", out)   # the name of an argument


@unittest.skipUnless(LEAN, "needs Lean")
class Compiled(unittest.TestCase):
    def test_bad_names(self):
        """Lean finds each of these, and nothing in names that are right."""
        text = (HERE / "CheckNames.lean").read_text(encoding="utf-8").replace("{imports}", "import Mathlib.Basic.Real.Basic", 1)
        body, call = text.rsplit("run_meta ", 1)
        good = ("namespace OSR.Good\nnoncomputable def halfAngle : ℝ := 0\ndef points : Set ℝ := {0}\ndef IsHalf (x : ℝ) : Prop := x = 0\n"
                "theorem halfAngle_eq : halfAngle = 0 := rfl\ntheorem isHalf_zero : IsHalf 0 := rfl\n"
                "theorem halfAngle_notMem_empty : halfAngle ∉ (∅ : Set ℝ) := by simp\n"
                "structure Pair where\n  X_odd : Nat\ninstance odd_instance : Inhabited Pair := ⟨⟨0⟩⟩\nend OSR.Good\n")
        unknown = "namespace OSR.Good\ntheorem quarterAngle_eq : True := trivial\nend OSR.Good\n"
        path = ROOT / ".lake/build/test_check_names.lean"
        path.write_text(f"{body}\n{BAD_FILE}\n{good}\n{unknown}\nrun_meta {call.replace('{modules}', '')}", encoding="utf-8")
        out = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True).stdout
        found = set(re.findall(r"error: (OSR\.[\w.]+): ", out))
        self.assertEqual(found, {*(f"OSR.toolkit.{n}" for n in BAD_NAMES), "OSR.Good.quarterAngle_eq"}, out)


if __name__ == "__main__":
    unittest.main(argv=[a for a in sys.argv if a != "--lean"])
