module

public import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules001To005OfSinPowerAndTanPower
public import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules017To018OfSecPowerAndTanPower
public import OSR.Rubi.Chapter04.Section04_01_00_03.ProofsRules002To004OfSecPowerAndCscPowerBySubstitution
public import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules015To018WithPowersOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
public import OSR.Rubi.Chapter04.Section04_01_01_03.ProofsRules001To002OfTanPower
public import OSRTest.Witnesses.Applies
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Checks of rules (sine, sections 4.1.0 and 4.1.1): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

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
open OSR OSR.Calculus Filter Topology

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

end

end OSR.Toolkit
