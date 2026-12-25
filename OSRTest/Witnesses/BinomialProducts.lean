module

public import OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRules002To057ByRewriting
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To081AndUnreleasedRules070To072AndVersion4_16Rules001To069
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To050AndVersion4_16Rules001To042
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsRules027To040
public import OSR.Rubi.Chapter01.Section01_01_02_06.ProofsRules001To020OfXPowerAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRules001To025OfQuadraticBinomialPowerAndLinearPowerByReduction
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules026To051OfQuadraticBinomialPowerAndXPowerByReduction
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules052To078OfQuadraticBinomialPowerAndLinearPowerByReduction
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules079To103OfLinearPower
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules105To126OfLinearPower
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To116
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
public import OSR.Toolkit.TrinomialProducts
public import OSRTest.Witnesses.Applies
public import OSRTest.Witnesses.SampleValues
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules002To024
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MiscellaneousAlgebraic
import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! Checks of rules (binomial products): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy := by
  let sample : String → K := fun s => if s="d" then 5 else 1
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy,Defined,eval,Condition.Holds,sample,toInt_one_eq_some,toInt_two]
  · filter_upwards with z
    projectNum [Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy,Defined,eval,sample,toInt_one_eq_some,toInt_two]
  · projectNum [Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy,eval,sample,toInt_one_eq_some,toInt_two]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy := Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy := Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

def _root_.OSR.Rubi.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionCopyFirst : CalculusRule where
  id := "integration.release4173_5_3_4_r57"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:57"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "ImaginaryI") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1)))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .int (.var "p"), .gt (.var "p") (.int (0))]
  independent := ["ImaginaryI", "a", "b", "c", "d", "e", "p"]
  priority := 5546
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#57", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

theorem _root_.OSR.Rubi.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionCopyFirst_not_holds_real_integer_exponents : ¬ Rubi.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionCopyFirst.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionCopyFirst.conditions Rubi.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionCopyFirst.body Rubi.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionCopyFirst.result Rubi.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionCopyFirst.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine not_reductionHolds_of_residual_integrand_undefined (fun s => if s = "d" then (-1 : ℝ) else if s = "p" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [Rubi.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionCopyFirst, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [Rubi.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionCopyFirst, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [Rubi.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionCopyFirst, Condition.Holds, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [Rubi.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionCopyFirst, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion with NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0] (numerically checked) -/
def _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "q", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 9005
  description := "rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion with NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0] (numerically checked)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:38" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#38"

/-- rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion with NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0] (numerically checked) -/
def _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 9107
  description := "rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion with NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0] (numerically checked)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:12" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#12"

end

section

open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy_not_holds_real_integer_exponents : ¬ Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy.conditions Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy.body Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy.result Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "b" then 1 else 0) (0 : ℝ) (by simp [Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_neg_four, intValue_neg_five, intValue_neg_six, intValue_neg_seven, intValue_neg_eight, intValue_neg_nine, intValue_neg_ten, intValue_neg_eleven, intValue_neg_twelve, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_neg_four, intValue_neg_five, intValue_neg_six, intValue_neg_seven, intValue_neg_eight, intValue_neg_nine, intValue_neg_ten, intValue_neg_eleven, intValue_neg_twelve, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "b" then 1 else 0) "x" (0 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_neg_four, intValue_neg_five, intValue_neg_six, intValue_neg_seven, intValue_neg_eight, intValue_neg_nine, intValue_neg_ten, intValue_neg_eleven, intValue_neg_twelve, intValue_ofNat, intValue_neg_ofNat, assignmentWithIntegralValues] at h <;> norm_num at h

end

section

open OSR OSR.Calculus OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.3 #12** with `p > 0`: `(b e - a f) (c + d x) - (d e - c f) (a + b x) = (b c - a d) (e + f x)`. -/
theorem _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy_holds (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.conditions Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.body Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.result Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "c" + -1 * env "a" * env "d") ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy])
    simpa [Condition.Holds, Defined, eval] using h
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy])
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy, Defined, eval, hkp] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk1 : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have e3 : I.toInt? (env "p" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.body →
      (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy, Defined, eval, hkp, toInt_neg_one] at h
    refine ⟨?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, toInt_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, toInt_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy, Defined, eval, assignmentWithIntegralValues, toInt_neg_one]
      first | done | exact hW | tauto | simp_all
  · simp only [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (k - 1) * (env "a" + env "b" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, e3, e4, e5, toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ (k - 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e3, e4, e5, toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.body =
        (env "e" + env "f" * t) ^ k * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ := by
      simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy, eval, hkp, toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.integrals.map (·.1)) Φ "x" w) Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.result) =
        fun w => (env "b" * env "e" + -1 * env "a" * env "f") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w + (-1 * (env "d" * env "e" + -1 * env "c" * env "f")) * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy, eval, assignmentWithIntegralValues, toInt_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYE : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 1) * (env "e" + env "f" * t) := by
      rw [← zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hYE, mul_inv]
    have hU : (env "a" + env "b" * t) * (env "a" + env "b" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.1
    have hV : (env "c" + env "d" * t) * (env "c" + env "d" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    have hu : (env "b" * env "c" + -1 * env "a" * env "d") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = 1 := mul_inv_cancel₀ hW
    generalize (env "e" + env "f" * t) ^ (k - 1) = Y
    generalize (env "a" + env "b" * t)⁻¹ = U at hU ⊢
    generalize (env "c" + env "d" * t)⁻¹ = V at hV ⊢
    generalize (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = u at hu ⊢
    linear_combination (Y * U * V * (env "e" + env "f" * t)) * hu - (Y * (env "b" * env "e" + -1 * env "a" * env "f") * u * U) * hV +
      (Y * (env "d" * env "e" + -1 * env "c" * env "f") * u * V) * hU

theorem _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy_holds_real_integer_exponents : Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.Holds .real :=
  Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy_holds FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy_holds_complex_integer_exponents : Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.Holds .complex :=
  Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy_holds FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

/-- **1.1.1.4 #38** with `p > 0`: `(b e - a f) (c + d x) - (d e - c f) (a + b x) = (b c - a d) (e + f x)`. -/
theorem _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy_holds (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.conditions Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.body Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.result Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "c" + -1 * env "a" * env "d") ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy])
    simpa [Condition.Holds, Defined, eval] using h
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy])
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, Defined, eval, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | qg
  · exfalso
    have h := hF.self_of_nhds
    simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, Defined, eval, hkp, hkq] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk1 : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have e3 : I.toInt? (env "p" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.body →
      (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ (qg < 0 → (env "g" + env "h" * w) ≠ 0) := by
    intro w h
    simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, Defined, eval, hkp, hkq, toInt_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0, hG0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, hkq, toInt_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0, hG0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, hkq, toInt_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, Defined, eval, assignmentWithIntegralValues, toInt_neg_one]
      first | done | exact hW | tauto | simp_all
  · simp only [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (k - 1) * (env "g" + env "h" * t) ^ qg * (env "a" + env "b" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, e3, e4, e5, hkq, toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ (k - 1) * (env "g" + env "h" * t) ^ qg * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e3, e4, e5, hkq, toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.body =
        (env "e" + env "f" * t) ^ k * (env "g" + env "h" * t) ^ qg * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ := by
      simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, eval, hkp, hkq, toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.integrals.map (·.1)) Φ "x" w) Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.result) =
        fun w => (env "b" * env "e" + -1 * env "a" * env "f") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w + (-1 * (env "d" * env "e" + -1 * env "c" * env "f")) * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, eval, assignmentWithIntegralValues, toInt_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYE : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 1) * (env "e" + env "f" * t) := by
      rw [← zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hYE, mul_inv]
    have hU : (env "a" + env "b" * t) * (env "a" + env "b" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.1
    have hV : (env "c" + env "d" * t) * (env "c" + env "d" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.2.1
    have hu : (env "b" * env "c" + -1 * env "a" * env "d") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = 1 := mul_inv_cancel₀ hW
    generalize (env "e" + env "f" * t) ^ (k - 1) = Y
    generalize (env "g" + env "h" * t) ^ qg = Z
    generalize (env "a" + env "b" * t)⁻¹ = U at hU ⊢
    generalize (env "c" + env "d" * t)⁻¹ = V at hV ⊢
    generalize (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = u at hu ⊢
    linear_combination ((Y * Z) * U * V * (env "e" + env "f" * t)) * hu - ((Y * Z) * (env "b" * env "e" + -1 * env "a" * env "f") * u * U) * hV +
      ((Y * Z) * (env "d" * env "e" + -1 * env "c" * env "f") * u * V) * hU

theorem _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy_holds_real_integer_exponents : Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.Holds .real :=
  Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy_holds FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy_holds_complex_integer_exponents : Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.Holds .complex :=
  Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy_holds FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section

open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded_not_holds_real_integer_exponents : ¬ Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.conditions Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.body Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.result Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) (1 : ℝ) (by simp [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (Eventually.of_forall fun w => by simp [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (fun h w => w * (((Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat, intValue_neg_six, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded_not_holds_complex_integer_exponents : ¬ Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.conditions Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.body Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.result Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) (1 : ℂ) (by simp [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (Eventually.of_forall fun w => by simp [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (fun h w => w * (((Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat, intValue_neg_six, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded_not_holds_real_integer_exponents : ¬ Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.conditions Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.body Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.result Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded_not_holds_complex_integer_exponents : ¬ Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.conditions Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.body Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.result Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded_not_holds_real_integer_exponents : ¬ Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.conditions Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.body Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.result Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℝ) (by simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded_not_holds_complex_integer_exponents : ¬ Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.conditions Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.body Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.result Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℂ) (by simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem _root_.OSR.Rubi.rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem _root_.OSR.Rubi.rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion.result) :
    env "b" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem _root_.OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion.result) :
    env "b" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting := by
  let sample := fun s:String => if s="f1" ∨ s="f2" ∨ s="m" ∨ s="n" ∨ s="n2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting := Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem x_power_times_quadratic_binomial_power_rule_applies : RuleAppliesAtOneWithNonzeroIntegrand .real Rubi.rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using intValue_real_intCast 2
  have one : intValue? (1:ℝ)=some 1 := by simpa using intValue_real_intCast 1
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using intValue_real_intCast (-1)
  have m : intValue? (-3:ℝ)=some (-3) := by simpa using intValue_real_intCast (-3)
  refine ⟨Rubi.Section01_01_02_03.sampleWithGivenBDM 1 0 (-3),?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,Rubi.Section01_01_02_03.sampleWithGivenBDM,Condition.Holds,Defined,eval,FieldInterpretation.real,neg]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    projectNum [Rubi.rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,Rubi.Section01_01_02_03.sampleWithGivenBDM,Defined,eval,FieldInterpretation.real,one,two,m,hv]
  · projectNum [Rubi.rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,Rubi.Section01_01_02_03.sampleWithGivenBDM,eval,FieldInterpretation.real,one,two,m]

theorem linear_times_quadratic_binomial_power_over_x_sq_rule_applies : RuleAppliesAtOneWithNonzeroIntegrand .real Rubi.rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using intValue_real_intCast 2
  have one : intValue? (1:ℝ)=some 1 := by simpa using intValue_real_intCast 1
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using intValue_real_intCast (-1)
  refine ⟨Rubi.Section01_01_02_03.sampleWithGivenBDM 1 1 0,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction,Rubi.Section01_01_02_03.sampleWithGivenBDM,Condition.Holds,Defined,eval,FieldInterpretation.real,two]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    projectNum [Rubi.rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction,Rubi.Section01_01_02_03.sampleWithGivenBDM,Defined,eval,FieldInterpretation.real,one,two,neg,hv]
  · projectNum [Rubi.rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction,Rubi.Section01_01_02_03.sampleWithGivenBDM,eval,FieldInterpretation.real,one,two,neg]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *

  · norm_num [Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion := Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion := Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *

  · norm_num [Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate := Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate := Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion := Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate := Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *

  · norm_num [Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion := Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion := Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *

  · norm_num [Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate := Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate := Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion := by
  let sample := fun s:String => if s="c" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    have h0 : ContinuousAt (fun z:K => 2+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 2+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
    all_goals tauto
  · norm_num [Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion := Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion := Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion := by
  let sample := fun s:String => if s="c" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    have h0 : ContinuousAt (fun z:K => 2+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 2+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
    all_goals tauto
  · norm_num [Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion := Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion := Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion := by
  let sample := fun s:String => if s="c" ∨ s="m" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    have h0 : ContinuousAt (fun z:K => 1+z^2) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 1+z^2) 1 ≠ 0)
    have h1 : ContinuousAt (fun z:K => 2+z^2) 1 := by fun_prop
    have v1 := h1.eventually_ne (by norm_num : (fun z:K => 2+z^2) 1 ≠ 0)
    filter_upwards [v0,v1] with z v0 v1
    norm_num [Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
    all_goals tauto
  · norm_num [Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

theorem _root_.OSR.Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion := Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion := Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion := by
  let sample := fun s:String => if s="c" ∨ s="m" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion := Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion := Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate := Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion := Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate := Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_real_with_heads_integer_exponents : ¬ ReductionHolds FieldInterpretation.real "x"
    (Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.conditions ++ [.ne (.var "e") (.int 0)]) Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.body Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.result Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals :=
  Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_of_laws_integer_exponents _

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_complex_with_heads_integer_exponents : ¬ ReductionHolds FieldInterpretation.complex "x"
    (Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.conditions ++ [.ne (.var "e") (.int 0)]) Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.body Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.result Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals :=
  Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_of_laws_integer_exponents _

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_not_holds_real_with_condition_e_ne_zero : ¬ ReductionHolds FieldInterpretation.real "x"
    (Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.conditions ++ [.ne (.var "e") (.int 0)]) Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.body Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.result Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.integrals :=
  Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_not_holds_real_with_heads_integer_exponents_aux

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion := by
  let sample := fun s:String => if s="b" ∨ s="m" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion := Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion := Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting := by
  let sample := fun s:String => if s="b" then -1 else if s="a" then 4 else if s="c" then 2 else (1:K)
  have near : ∀ᶠ z in 𝓝 (1:K), 4+-z^2≠0 :=
    (show ContinuousAt (fun z:K => 4+-z^2) 1 by fun_prop).eventually_ne (by norm_num)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards [near] with z hz
    projectNum [Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some,hz] 
  · projectNum [Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting := Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting := Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate := by
  let sample := fun s:String => if s="b" ∨ s="d" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate := Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate := Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion := by
  let sample := fun s:String => if s="n" then -1 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion := Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate := by
  let sample := fun s:String => if s="n" then -1 else if s="d" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate := Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion := by
  let sample := fun s:String => if s="p" then -1 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion := Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate := by
  let sample := fun s:String => if s="p" then -1 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate := Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion := by
  let sample := fun s:String => if s="p" ∨ s="q" then -1 else if s="c" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion := Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate := by
  let sample := fun s:String => if s="p" ∨ s="q" then -1 else if s="c" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate := Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion := by
  let sample := fun _:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion := Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion := Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate := by
  let sample := fun s:String => if s="m" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate := Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting := by
  let sample := fun s:String => if s="a" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting := Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting := Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting := by
  let sample := fun s:String => if s="b" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting := Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting := Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="a" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="b" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="c" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting := Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting := Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate,Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate,Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate,Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate := Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate := Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting := by
  let sample := fun s:String => if s="m" ∨ s="n" ∨ s="p" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting := Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting := by
  let sample := fun s:String => if s="d" ∨ s="mm" then -1 else if s="c" then 4 else if s="a" ∨ s="n2" then 2 else (1:K)
  have near : ∀ᶠ z in 𝓝 (1:K), 2+z≠0 :=
    (show ContinuousAt (fun z:K => 2+z) 1 by fun_prop).eventually_ne (by norm_num)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards [near] with z hz
    projectNum [Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some,hz] 
  · projectNum [Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting := Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting := Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate := by
  let sample := fun s:String => if s="d" ∨ s="mm" then -1 else if s="c" then 4 else if s="a" then 2 else if s="b" then 1 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate := Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate := Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus OSR.Toolkit

open Lean.Parser.Tactic

local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_result_defined_only_if (env : String → ℝ)
    (src : Defined FieldInterpretation.real env Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals[0].2) :
    env "d"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by simp)
  project [Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,FieldInterpretation.real,Defined,eval,im] at src
  grind

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting_result_defined_only_if (env : String → ℝ)
    (src : Defined FieldInterpretation.real env Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting.integrals[0].2) :
    env "c"≠0 ∧ env "d"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by simp)
  project [Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,FieldInterpretation.real,Defined,eval,im] at src
  grind

theorem _root_.OSR.Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting_result_defined_only_if (env : String → ℝ)
    (src : Defined FieldInterpretation.real env Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by simp)
  project [Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting,FieldInterpretation.real,Defined,eval,im] at src
  grind

end

section

open OSR OSR.Calculus OSR.Toolkit

open Lean.Parser.Tactic

variable {K : Type} [NontriviallyNormedField K]

open Filter Topology

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_weightedReductionHoldsWithVaryingParameters : WeightedReductionHoldsWithVaryingParameters Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate := weightedReductionHoldsWithVaryingParameters_of_weightedRecurrenceStep Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_weightedRecurrenceStep_real

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_weightedReductionHoldsWithVaryingParameters : WeightedReductionHoldsWithVaryingParameters Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate := weightedReductionHoldsWithVaryingParameters_of_weightedRecurrenceStep Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_weightedRecurrenceStep_real

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate,Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate,Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate,Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]; positivity
  · projectNum [Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate,Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate,Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]; positivity
  · projectNum [Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate,Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]; positivity
  · projectNum [Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

end

end OSR.Toolkit
