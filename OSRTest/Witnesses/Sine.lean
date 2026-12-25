module

public import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules001To034OfTanPowerByReduction
public import OSR.Rubi.Chapter04.Section04_01_00_03.ProofsRules002To020OfCscPowerAndSecPower
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules001To037
public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules003To022
public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules029To050OfXPowerByReduction
public import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules001To040
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
public import OSR.Rubi.Chapter04.Section04_01_01_03.ProofsRules001To072OfPowerOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To046
public import OSR.Rubi.Chapter04.Section04_01_05.ProofsRules001To025OfPowerOfLinearInCosAndSin
public import OSRTest.Witnesses.Applies
public import OSRTest.Witnesses.SampleValues
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! Checks of rules (sine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ), RuleAppliesAt .real Rubi.rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Condition.Holds, Defined, eval, env, FieldInterpretation.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Defined, eval, env, FieldInterpretation.real, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ), RuleAppliesAt .real Rubi.rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion env t := by
  let env : String → ℝ := fun s => if s = "c" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion, Condition.Holds, Defined, eval, env, FieldInterpretation.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion, Defined, eval, env, FieldInterpretation.real, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ), RuleAppliesAt .real Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion env t := by
  let env : String → ℝ := fun _ => 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, Condition.Holds, Defined, eval, env, FieldInterpretation.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, Defined, eval, env, FieldInterpretation.real, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_applies_somewhere_complex : ∃ (env : String → ℂ) (t : ℂ), RuleAppliesAt .complex Rubi.rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting env t := by
  let env : String → ℂ := fun s => if s = "e" then ((Real.pi/4 : ℝ):ℂ) else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Condition.Holds, Defined, eval, env, FieldInterpretation.complex]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Defined, eval, env, FieldInterpretation.complex, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
    rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_tan]
    norm_num [Real.cos_pi_div_four, Real.tan_pi_div_four]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion_applies_somewhere_complex : ∃ (env : String → ℂ) (t : ℂ), RuleAppliesAt .complex Rubi.rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion env t := by
  let env : String → ℂ := fun s => if s = "c" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion, Condition.Holds, Defined, eval, env, FieldInterpretation.complex]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion, Defined, eval, env, FieldInterpretation.complex, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_applies_somewhere_complex : ∃ (env : String → ℂ) (t : ℂ), RuleAppliesAt .complex Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion env t := by
  let env : String → ℂ := fun _ => 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, Condition.Holds, Defined, eval, env, FieldInterpretation.complex]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, Defined, eval, env, FieldInterpretation.complex, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

end

section
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_02_01Rule091TwoPowersOfLinearInSinReductionCopy_not_holds_real_integer_exponents : ¬ Rubi.rubi04_01_02_01Rule091TwoPowersOfLinearInSinReductionCopy.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi04_01_02_01Rule091TwoPowersOfLinearInSinReductionCopy.conditions Rubi.rubi04_01_02_01Rule091TwoPowersOfLinearInSinReductionCopy.body Rubi.rubi04_01_02_01Rule091TwoPowersOfLinearInSinReductionCopy.result Rubi.rubi04_01_02_01Rule091TwoPowersOfLinearInSinReductionCopy.integrals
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
  refine not_reductionHolds_of_residual_integrand_undefined (fun s => if s = "a" then (4 : ℝ) else if s = "d" then (-1 : ℝ) else if s = "m" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [Rubi.rubi04_01_02_01Rule091TwoPowersOfLinearInSinReductionCopy, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [Rubi.rubi04_01_02_01Rule091TwoPowersOfLinearInSinReductionCopy, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [Rubi.rubi04_01_02_01Rule091TwoPowersOfLinearInSinReductionCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [Rubi.rubi04_01_02_01Rule091TwoPowersOfLinearInSinReductionCopy, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

theorem _root_.OSR.Rubi.rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionSuperseded_not_holds_real_integer_exponents : ¬ Rubi.rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionSuperseded.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionSuperseded.conditions Rubi.rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionSuperseded.body Rubi.rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionSuperseded.result Rubi.rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionSuperseded.integrals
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
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" then ((1 : ℝ) / 2) else if s = "g" then (3 : ℝ) else if s = "m" then (2 : ℝ) else if s = "p" then (-3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [Rubi.rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionSuperseded, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [Rubi.rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionSuperseded, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((Rubi.rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionSuperseded.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "a" then ((1 : ℝ) / 2) else if s = "g" then (3 : ℝ) else if s = "m" then (2 : ℝ) else if s = "p" then (-3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [Rubi.rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [Rubi.rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [Rubi.rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionSuperseded, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, assignmentWithIntegralValues] at h

theorem _root_.OSR.Rubi.rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopyCopy_not_holds_real_integer_exponents : ¬ Rubi.rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopyCopy.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopyCopy.conditions Rubi.rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopyCopy.body Rubi.rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopyCopy.result Rubi.rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopyCopy.integrals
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
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" then ((-1 : ℝ) / 2) else if s = "b" then ((1 : ℝ) / 2) else if s = "n" then (1 : ℝ) else if s = "p" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [Rubi.rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopyCopy, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [Rubi.rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopyCopy, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((Rubi.rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopyCopy.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "a" then ((-1 : ℝ) / 2) else if s = "b" then ((1 : ℝ) / 2) else if s = "n" then (1 : ℝ) else if s = "p" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [Rubi.rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopyCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [Rubi.rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopyCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [Rubi.rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopyCopy, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, assignmentWithIntegralValues] at h

theorem _root_.OSR.Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond_not_holds_real_integer_exponents : ¬ Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.conditions Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.body Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.result Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond_not_holds_complex_integer_exponents : ¬ Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.conditions Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.body Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.result Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy_not_holds_real_integer_exponents : ¬ Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.conditions Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.body Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.result Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy_not_holds_complex_integer_exponents : ¬ Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.conditions Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.body Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.result Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment (env : String → ℝ) : ℝ := env "a"+env "b"*Real.sin (env "e"+env "f"*env "x")

theorem mul_inv_sqrt_eq_sqrt_of_pos {P : ℝ} (h : 0<P) : P*(Real.sqrt P)⁻¹ = Real.sqrt P := by
  have h₂ := Real.sq_sqrt h.le
  field_simp [(Real.sqrt_pos.mpr h).ne']
  nlinarith only [h₂]

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate_integrand_defined_iff_with_positive_radicand (env : String → ℝ) :
    Defined FieldInterpretation.real env Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.body ↔
      Defined FieldInterpretation.real env Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy.body ∧ 0 < Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment env := by
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rnorm [Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy,Defined,eval,FieldInterpretation.real,Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment,im,i2]
  have positive : (0 ≤ Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment env ∧ Real.sqrt (Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment env)≠0) ↔ 0 < Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment env := by
    constructor
    · intro h
      exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) h.2.symm)
    · intro h
      exact ⟨h.le,(Real.sqrt_pos.mpr h).ne'⟩
  unfold Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment at positive
  tauto

theorem _root_.OSR.Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate_integrand_of_residual_integral_eq_integrand (env : String → ℝ) (h : 0 < Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment env) :
    eval FieldInterpretation.real env Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.body = eval FieldInterpretation.real env Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy.body := by
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have eqr := mul_inv_sqrt_eq_sqrt_of_pos h
  unfold Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment at eqr
  rnorm [Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy,eval,FieldInterpretation.real,im,i2,eqr]

theorem _root_.OSR.Rubi.rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerate_integrand_defined_iff_with_positive_radicand (env : String → ℝ) :
    Defined FieldInterpretation.real env Rubi.rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.body ↔
      Defined FieldInterpretation.real env Rubi.rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy.body ∧ 0 < Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment env := by
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rnorm [Rubi.rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,Rubi.rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy,Defined,eval,FieldInterpretation.real,Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment,im,i2]
  have positive : (0 ≤ Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment env ∧ Real.sqrt (Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment env)≠0) ↔ 0 < Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment env := by
    constructor
    · intro h
      exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) h.2.symm)
    · intro h
      exact ⟨h.le,(Real.sqrt_pos.mpr h).ne'⟩
  unfold Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment at positive
  tauto

theorem _root_.OSR.Rubi.rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerate_integrand_of_residual_integral_eq_integrand (env : String → ℝ) (h : 0 < Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment env) :
    eval FieldInterpretation.real env Rubi.rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.body = eval FieldInterpretation.real env Rubi.rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy.body := by
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have eqr := mul_inv_sqrt_eq_sqrt_of_pos h
  unfold Rubi.rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.sharedSampleAssignment at eqr
  rnorm [Rubi.rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,Rubi.rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy,eval,FieldInterpretation.real,im,i2,eqr]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate_applies_somewhere_real : ∃ env : String → ℝ, RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate env 0 := by
  let env : String → ℝ := fun k => if k="c" then 0 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, env, i2, im]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1 + Real.sin x :=
      (continuous_const.add Real.continuous_sin).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < 1+Real.sin 0))
    filter_upwards [hp] with x hx
    have sn := (Real.sqrt_pos.mpr hx).ne'
    have nonneg := hx.le
    rnorm [Rubi.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, env, i2, im, sn, nonneg]

theorem _root_.OSR.Rubi.rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate_applies_somewhere_real : ∃ env : String → ℝ, RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate env 0 := by
  let env : String → ℝ := fun k => if k="c" then 2 else if k="d" ∨ k="e" then 0 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, env, i2, im]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1 + Real.sin x :=
      (continuous_const.add Real.continuous_sin).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < 1+Real.sin 0))
    filter_upwards [hp] with x hx
    have sn := (Real.sqrt_pos.mpr hx).ne'
    have nonneg := hx.le
    rnorm [Rubi.rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, env, i2, im, sn, nonneg]

end

section
open OSR OSR.Calculus Filter Topology

theorem eventually_one_add_sin_pos_near_zero : ∀ᶠ z in 𝓝 (0:ℝ),0<1+Real.sin z ∧ 0<2+Real.sin z := by
  have h : ContinuousAt Real.sin 0 := Real.continuous_sin.continuousAt
  have h1 := (h.const_add 1) (Ioi_mem_nhds (show 0<1+Real.sin 0 by norm_num))
  have h2 := (h.const_add 2) (Ioi_mem_nhds (show 0<2+Real.sin 0 by norm_num))
  filter_upwards [h1,h2] with z h1 h2 using ⟨h1,h2⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t,RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 1 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]
  · filter_upwards [eventually_one_add_sin_pos_near_zero] with z h
    norm_num [Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,h.1,h.2,h.1.le,Real.sqrt_ne_zero'.2 h.1,h.2.ne']
  · norm_num [Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t,RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 1 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]
  · filter_upwards [eventually_one_add_sin_pos_near_zero] with z h
    norm_num [Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,h.1,h.2,h.1.le,Real.sqrt_ne_zero'.2 h.1,h.2.ne']
  · norm_num [Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]

end

section
open OSR OSR.Calculus Filter Topology

/-- Deleting the stationary phase permits the source to meet a cosine zero. -/
def sineRuleWithConditionCosENonzero : CalculusRule :=
  { Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy with
    conditions := Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy.conditions ++ [_root_.OSR.Toolkit.conditionCosineOfENonzero] }

def _root_.OSR.Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting.sampleAssignmentInWitnessesSine (s : String) : ℝ :=
  if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "f" then 1 else if s = "d" then -1 else 0

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting_not_holds_real_integer_exponents_second_proof : ¬ (_root_.OSR.Toolkit.sineRuleWithConditionCosENonzero.Holds .real) := by
  apply not_holds_real_of_antiderivRec_result_undefined _root_.OSR.Toolkit.sineRuleWithConditionCosENonzero rfl Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting.sampleAssignmentInWitnessesSine (Real.pi / 2)
  · intro j hj
    simp only [_root_.OSR.Toolkit.sineRuleWithConditionCosENonzero,Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    rfl
  · intro g hg
    simp only [_root_.OSR.Toolkit.sineRuleWithConditionCosENonzero,Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> norm_num [_root_.OSR.Toolkit.conditionCosineOfENonzero,Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting.sampleAssignmentInWitnessesSine,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · have near : ∀ᶠ w in 𝓝 (Real.pi/2), 0 < Real.sin w :=
      Real.continuous_sin.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < Real.sin (Real.pi/2)))
    filter_upwards [near] with w hw
    have hi := Real.sin_le_one w
    have lo := Real.neg_one_le_sin w
    norm_num [_root_.OSR.Toolkit.sineRuleWithConditionCosENonzero,Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting.sampleAssignmentInWitnessesSine,Defined,eval,FieldInterpretation.real,RealFunctions.csc,hw.ne']
    constructor <;> linarith
  · intro Φ
    norm_num [_root_.OSR.Toolkit.sineRuleWithConditionCosENonzero,Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting.sampleAssignmentInWitnessesSine,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,assignmentWithIntegralValues]

end

section
open OSR OSR.Calculus Filter Topology

def sineRuleWithConditionFZero : CalculusRule :=
  { Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy with
    conditions := Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy.conditions ++ [_root_.OSR.Toolkit.conditionFIsZero] }

noncomputable def _root_.OSR.Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting.sampleAssignment (s : String) : ℝ :=
  if s = "e" then Real.pi / 2 else if s = "a" ∨ s = "b" ∨ s = "c" then 1 else if s = "d" then -1 else 0

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting_not_holds_real_integer_exponents : ¬ (_root_.OSR.Toolkit.sineRuleWithConditionFZero.Holds .real) := by
  apply not_holds_real_of_antiderivRec_result_undefined _root_.OSR.Toolkit.sineRuleWithConditionFZero rfl Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting.sampleAssignment 0
  · intro j hj
    simp only [_root_.OSR.Toolkit.sineRuleWithConditionFZero,Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    rfl
  · intro g hg
    simp only [_root_.OSR.Toolkit.sineRuleWithConditionFZero,Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> norm_num [_root_.OSR.Toolkit.conditionFIsZero,Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting.sampleAssignment,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · exact Eventually.of_forall fun w => by
      norm_num [_root_.OSR.Toolkit.sineRuleWithConditionFZero,Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting.sampleAssignment,Defined,eval,FieldInterpretation.real,RealFunctions.csc]
  · intro Φ
    norm_num [_root_.OSR.Toolkit.sineRuleWithConditionFZero,Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting.sampleAssignment,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,assignmentWithIntegralValues]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate_applies_somewhere_real : ∃ ρ t, RealRuleAppliesAt Rubi.rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate ρ t := by
  let env : String → ℝ := fun key => if key="e" then Real.pi/4 else 1
  refine ⟨env,0,?_,?_⟩
  · rn [Rubi.rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,env,RealFunctions.sec,RealFunctions.csc,Condition.Holds]
  · have S : Real.sin (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.sin_pi_div_four]; positivity
    have C : Real.cos (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.cos_pi_div_four]; positivity
    have nearS : ∀ᶠ w in 𝓝 (0:ℝ), Real.sin (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.sin (Real.pi/4+w)) 0 by fun_prop).eventually_ne S
    have nearC : ∀ᶠ w in 𝓝 (0:ℝ), Real.cos (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.cos (Real.pi/4+w)) 0 by fun_prop).eventually_ne C
    filter_upwards [nearS,nearC] with w sw cw
    rn [Rubi.rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,env,RealFunctions.sec,RealFunctions.csc,sw,cw]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting_applies_somewhere_real_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting env t := by
  let env : String → ℝ := fun s => if s = "c" then 0 else if s = "n" then -1 else 1
  have near : ∀ᶠ z in 𝓝 (0 : ℝ), Real.cos z + Real.sin z ≠ 0 :=
    (show ContinuousAt (fun z => Real.cos z + Real.sin z) 0 by fun_prop).eventually_ne (by simp)
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · filter_upwards [near] with z h
    norm_num [Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,Defined,eval,FieldInterpretation.real,h]
  · norm_num [Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,eval,FieldInterpretation.real]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting_applies_somewhere_complex_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting env t := by
  let env : String → ℂ := fun s => if s = "c" then 0 else if s = "n" then -1 else 1
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), Complex.cos z + Complex.sin z ≠ 0 :=
    (show ContinuousAt (fun z => Complex.cos z + Complex.sin z) 0 by fun_prop).eventually_ne (by simp)
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.complex]
  · filter_upwards [near] with z h
    norm_num [Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,Defined,eval,FieldInterpretation.complex,h]
  · norm_num [Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,eval,FieldInterpretation.complex]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

def trigonometricSampleParameter : String → ℝ
  | "m" => -1 | "n" => 0 | "e" => 0 | _ => 1

theorem eventually_cos_ne_zero_near_zero : ∀ᶠ w in 𝓝 (0:ℝ), Real.cos w ≠ 0 :=
  Real.continuous_cos.continuousAt.eventually_ne (by simp)

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "atSample" simpArgs (location)? : tactic
macro_rules
  | `(tactic| atSample [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate _root_.OSR.Toolkit.trigonometricSampleParameter 0 := by
  have im : intValue? (-1:ℝ) = some (-1:ℤ) := by simpa using intValue_real_intCast (-1)
  have iz : intValue? (0:ℝ) = some (0:ℤ) := by simpa using intValue_real_intCast 0
  constructor
  · intro g hg
    simp only [Rubi.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> atSample [Condition.Holds, Defined, eval, FieldInterpretation.real, _root_.OSR.Toolkit.trigonometricSampleParameter]
  · filter_upwards [eventually_cos_ne_zero_near_zero] with w hw
    atSample [Rubi.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, _root_.OSR.Toolkit.trigonometricSampleParameter, im, iz, hw, RealFunctions.sec]

theorem _root_.OSR.Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate _root_.OSR.Toolkit.trigonometricSampleParameter 0 := by
  have im : intValue? (-1:ℝ) = some (-1:ℤ) := by simpa using intValue_real_intCast (-1)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := by simpa using intValue_real_intCast 1
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := by simpa using intValue_real_intCast 2
  have hs : ∀ᶠ w in 𝓝 (0:ℝ), 1 + Real.sin w ≠ 0 :=
    (continuousAt_const.add Real.continuous_sin.continuousAt).eventually_ne (by simp)
  constructor
  · intro g hg
    simp only [Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> atSample [Condition.Holds, Defined, eval, FieldInterpretation.real, _root_.OSR.Toolkit.trigonometricSampleParameter, i2]
  · filter_upwards [eventually_cos_ne_zero_near_zero, hs] with w hw hsw
    atSample [Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, _root_.OSR.Toolkit.trigonometricSampleParameter, im, i1, hw, hsw]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.sampleAssignmentInWitnessesSine : String → ℝ
  | "n" => 0
  | "e" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.sampleAssignmentInWitnessesSine 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate,Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate, Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.sampleAssignmentInWitnessesSine, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate, Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.sampleAssignmentInWitnessesSine, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.sampleAssignment : String → ℂ
  | "n" => 0
  | "e" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate_applies_somewhere_complex : RuleAppliesAtInItsVariable FieldInterpretation.complex Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate,Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate, Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have h := Complex.continuous_cos.continuousAt.eventually_ne (by simp : Complex.cos (0:ℂ)≠0)
    sampleDomain [Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate, Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

theorem _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSampleValues 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate,Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSampleValues, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · sampleDomain [Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSampleValues, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignment : String → ℂ
  | "m" => 0
  | "n" => 2
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_applies_somewhere_complex : RuleAppliesAtInItsVariable FieldInterpretation.complex Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate,Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · sampleDomain [Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSine : String → ℝ
  | "m" => 0
  | "n" => 2
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSine 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate,Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSine, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · sampleDomain [Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSine, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignment : String → ℂ
  | "m" => 0
  | "n" => 2
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_applies_somewhere_complex : RuleAppliesAtInItsVariable FieldInterpretation.complex Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate,Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · sampleDomain [Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

theorem _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.sampleAssignmentInWitnessesSampleValues 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate,Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    rnorm [Condition.Holds,Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.sampleAssignmentInWitnessesSampleValues, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · sampleDomain [Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.sampleAssignmentInWitnessesSampleValues, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.sampleAssignment : String → ℂ
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_applies_somewhere_complex : RuleAppliesAtInItsVariable FieldInterpretation.complex Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate,Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    rnorm [Condition.Holds,Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · sampleDomain [Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignmentInWitnessesSine : String → ℝ
  | "a" => 1
  | "b" => 0
  | "c" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignmentInWitnessesSine 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate,Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignmentInWitnessesSine, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignmentInWitnessesSine, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignment : String → ℂ
  | "a" => 1
  | "b" => 0
  | "c" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate_applies_somewhere_complex : RuleAppliesAtInItsVariable FieldInterpretation.complex Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate,Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have h := Complex.continuous_cos.continuousAt.eventually_ne (by simp : Complex.cos (0:ℂ)≠0)
    sampleDomain [Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment : String → ℝ
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate,Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · sampleDomain [Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment : String → ℝ
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate,Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · sampleDomain [Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment : String → ℝ
  | "m" => 0
  | "n" => 0
  | "c" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate _root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy, Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate, _root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy, Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate, _root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment : String → ℝ
  | "m" => 0
  | "n" => 0
  | "c" => Real.pi/2
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate _root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy, Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate, _root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have h : ∀ᶠ w in 𝓝 (0:ℝ), Real.sin (Real.pi/2+w) ≠ 0 :=
      (Real.continuous_sin.continuousAt.comp (continuousAt_const.add continuousAt_id)).eventually_ne (by simp)
    sampleDomain [Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy, Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate, _root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy_applies_somewhere_real :
    RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy _root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment 0 := by
  refine ⟨Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate_applies_somewhere_real.1, ?_⟩
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  sampleDomain [Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,Defined,eval,FieldInterpretation.real,_root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment,iz]

theorem _root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy_applies_somewhere_real :
    RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy _root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment 0 := by
  refine ⟨Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate_applies_somewhere_real.1, ?_⟩
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  sampleDomain [Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,Defined,eval,FieldInterpretation.real,_root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment,iz]

end

end OSR.Toolkit
