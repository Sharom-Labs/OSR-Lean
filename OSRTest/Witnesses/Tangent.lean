module

public import OSR.Rubi.Chapter04.Section04_03_01_02.ProofsRules022To026WithPowersOfSecAndLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules046To047OfTwoPowersOfLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules048To050OfTwoPowersOfLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules051To052ByReduction
public import OSR.Rubi.Chapter04.Section04_03_03_01.ProofsRules015To018OfLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_04_02.ProofsRule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution
public import OSR.Rubi.Chapter04.Section04_03_04_02.ProofsRule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction
public import OSR.Rubi.Chapter04.Section04_03_09.ProofsRule019TanPowerTimesPowerOfTrinomialInTanSubstitution
public import OSR.Rubi.Chapter04.Section04_03_09.ProofsRule020CotPowerTimesPowerOfTrinomialInCotSubstitution
public import OSRTest.Witnesses.Applies
public import OSRTest.Witnesses.SampleValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.IntegerLiterals
import OSRTest.Witnesses.TangentSamples

@[expose] public section
noncomputable section

/-! Checks of rules (tangent): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded_not_holds_real_integer_exponents : ¬ Rubi.rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded.conditions Rubi.rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded.body Rubi.rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded.result Rubi.rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded.integrals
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
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" then ((-1 : ℝ) / 2) else if s = "d" then (1 : ℝ) else if s = "m" then (1 : ℝ) else if s = "n" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [Rubi.rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [Rubi.rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((Rubi.rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "a" then ((-1 : ℝ) / 2) else if s = "d" then (1 : ℝ) else if s = "m" then (1 : ℝ) else if s = "n" then (2 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [Rubi.rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [Rubi.rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [Rubi.rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, assignmentWithIntegralValues] at h

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ), RuleAppliesAt .real Rubi.rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else if s = "n" ∨ s = "e" ∨ s = "f" then 0 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion, Condition.Holds, Defined, eval, env, FieldInterpretation.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion, Defined, eval, env, FieldInterpretation.real, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

theorem _root_.OSR.Rubi.rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ), RuleAppliesAt .real Rubi.rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else if s = "n" ∨ s = "e" ∨ s = "f" then 0 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion, Condition.Holds, Defined, eval, env, FieldInterpretation.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion, Defined, eval, env, FieldInterpretation.real, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

end

section
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded_not_holds_real_integer_exponents : ¬ Rubi.rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded.conditions Rubi.rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded.body Rubi.rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded.result Rubi.rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded.integrals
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
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" then (-1 : ℝ) else if s = "d" then (1 : ℝ) else if s = "f" then ((-1 : ℝ) / 2) else if s = "m" then (-3 : ℝ) else if s = "n" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [Rubi.rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [Rubi.rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((Rubi.rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "a" then (-1 : ℝ) else if s = "d" then (1 : ℝ) else if s = "f" then ((-1 : ℝ) / 2) else if s = "m" then (-3 : ℝ) else if s = "n" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [Rubi.rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [Rubi.rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [Rubi.rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionSuperseded, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, assignmentWithIntegralValues] at h

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem _root_.OSR.Rubi.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAt FieldInterpretation.real Rubi.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate (_root_.OSR.Toolkit.sampleOnesWithGivenPhase (Real.pi/4)) 0 := by
  apply rubi04_03_09_rule019_applies_at_scaled_phase
  have hr : Real.cos (Real.pi/4) ≠0 := by rw [Real.cos_pi_div_four]; positivity
  exact Real.continuous_cos.continuousAt.eventually_ne hr

theorem _root_.OSR.Rubi.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_applies_somewhere_complex : RuleAppliesAt FieldInterpretation.complex Rubi.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate (_root_.OSR.Toolkit.sampleOnesWithGivenPhase ((Real.pi/4 : ℝ):ℂ)) 0 := by
  apply rubi04_03_09_rule019_applies_at_scaled_phase
  have hr : Real.cos (Real.pi/4) ≠0 := by rw [Real.cos_pi_div_four]; positivity
  have hz : Complex.cos ((Real.pi/4 : ℝ):ℂ) ≠0 := by rw [← Complex.ofReal_cos]; exact_mod_cast hr
  exact Complex.continuous_cos.continuousAt.eventually_ne hz

theorem _root_.OSR.Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAt FieldInterpretation.real Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate (_root_.OSR.Toolkit.sampleOnesWithGivenPhase (Real.pi/4)) 0 := by
  apply rubi04_03_09_rule020_applies_at_scaled_phase
  have hr : Real.sin (Real.pi/4) ≠0 := by rw [Real.sin_pi_div_four]; positivity
  exact Real.continuous_sin.continuousAt.eventually_ne hr

theorem _root_.OSR.Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_applies_somewhere_complex : RuleAppliesAt FieldInterpretation.complex Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate (_root_.OSR.Toolkit.sampleOnesWithGivenPhase ((Real.pi/4 : ℝ):ℂ)) 0 := by
  apply rubi04_03_09_rule020_applies_at_scaled_phase
  have hr : Real.sin (Real.pi/4) ≠0 := by rw [Real.sin_pi_div_four]; positivity
  have hz : Complex.sin ((Real.pi/4 : ℝ):ℂ) ≠0 := by rw [← Complex.ofReal_sin]; exact_mod_cast hr
  exact Complex.continuous_sin.continuousAt.eventually_ne hz

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_applies_somewhere_real : ∃ ρ t, RealRuleAppliesAt Rubi.rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate ρ t := by
  let env : String → ℝ := fun key => if key="e" then Real.pi/4 else if key="m" then 2 else 1
  refine ⟨env,0,?_,?_⟩
  · rn [Rubi.rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,env,RealFunctions.sec,RealFunctions.csc,Condition.Holds]
  · have S : Real.sin (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.sin_pi_div_four]; positivity
    have C : Real.cos (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.cos_pi_div_four]; positivity
    have nearS : ∀ᶠ w in 𝓝 (0:ℝ), Real.sin (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.sin (Real.pi/4+w)) 0 by fun_prop).eventually_ne S
    have nearC : ∀ᶠ w in 𝓝 (0:ℝ), Real.cos (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.cos (Real.pi/4+w)) 0 by fun_prop).eventually_ne C
    filter_upwards [nearS,nearC] with w sw cw
    rn [Rubi.rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,env,RealFunctions.sec,RealFunctions.csc,sw,cw]

end

section
open OSR OSR.Calculus Filter Topology

theorem eventually_cos_and_one_add_tan_and_two_add_tan_ne_zero : ∀ᶠ z in 𝓝 (0:ℝ),Real.cos z≠0 ∧ 1+Real.tan z≠0 ∧ 2+Real.tan z≠0 := by
  have hc : Real.cos (0:ℝ)≠0 := by simp
  have h := (Real.hasDerivAt_tan hc).continuousAt
  have h1 := (h.const_add 1).eventually_ne (show 1+Real.tan 0≠0 by norm_num)
  have h2 := (h.const_add 2).eventually_ne (show 2+Real.tan 0≠0 by norm_num)
  filter_upwards [Real.continuous_cos.continuousAt.eventually_ne hc,h1,h2] with z h h1 h2 using ⟨h,h1,h2⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_neg_two
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction_applies_somewhere_real_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 3 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [eventually_cos_and_one_add_tan_and_two_add_tan_ne_zero] with z h
    norm_num [Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem _root_.OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 3 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [eventually_cos_and_one_add_tan_and_two_add_tan_ne_zero] with z h
    norm_num [Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_two
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction_applies_somewhere_real_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then -2 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [eventually_cos_and_one_add_tan_and_two_add_tan_ne_zero] with z h
    norm_num [Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem _root_.OSR.Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then -2 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [eventually_cos_and_one_add_tan_and_two_add_tan_ne_zero] with z h
    norm_num [Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction_applies_somewhere_real_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 2 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [eventually_cos_and_one_add_tan_and_two_add_tan_ne_zero] with z h
    norm_num [Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem _root_.OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 2 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [eventually_cos_and_one_add_tan_and_two_add_tan_ne_zero] with z h
    norm_num [Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_two
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction_applies_somewhere_real_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 1 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [eventually_cos_and_one_add_tan_and_two_add_tan_ne_zero] with z h
    norm_num [Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem _root_.OSR.Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 1 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [eventually_cos_and_one_add_tan_and_two_add_tan_ne_zero] with z h
    norm_num [Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem _root_.OSR.Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction_applies_somewhere_real_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 1 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction,Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [eventually_cos_and_one_add_tan_and_two_add_tan_ne_zero] with z h
    norm_num [Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction,Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction,Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem _root_.OSR.Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 1 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate,Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [eventually_cos_and_one_add_tan_and_two_add_tan_ne_zero] with z h
    norm_num [Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate,Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate,Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.sampleAssignmentInWitnessesTangent : String → ℝ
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

theorem _root_.OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.sampleAssignmentInWitnessesTangent 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate,Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.sampleAssignmentInWitnessesTangent, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.sampleAssignmentInWitnessesTangent, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.sampleAssignment : String → ℂ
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

theorem _root_.OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_applies_somewhere_complex : RuleAppliesAtInItsVariable FieldInterpretation.complex Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate,Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have h := Complex.continuous_cos.continuousAt.eventually_ne (by simp : Complex.cos (0:ℂ)≠0)
    sampleDomain [Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate.sampleAssignment : String → ℝ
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

theorem _root_.OSR.Rubi.rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate,Rubi.rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate, Rubi.rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    have ha : ∀ᶠ w in 𝓝 (0:ℝ), 1+Real.tan w≠0 :=
      (show ContinuousAt (fun u:ℝ => 1+Real.tan u) 0 from continuousAt_const.add (Real.hasDerivAt_tan (by simp)).continuousAt).eventually_ne (by simp)
    sampleDomain [Rubi.rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate, Rubi.rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

end OSR.Toolkit
