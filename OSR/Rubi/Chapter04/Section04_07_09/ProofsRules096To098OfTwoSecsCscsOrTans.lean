module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Semantics
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.Soundness
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx12.rubi479r94_counterexample_complex). -/
theorem rubi04_07_09Rule096TwoSecsExpansion_not_holds_complex_integer_exponents : ¬ rubi04_07_09Rule096TwoSecsExpansion.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi04_07_09Rule096TwoSecsExpansion.conditions rubi04_07_09Rule096TwoSecsExpansion.body rubi04_07_09Rule096TwoSecsExpansion.result rubi04_07_09Rule096TwoSecsExpansion.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine not_reductionHolds_of_result_undefined (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) (0 : ℂ) ?_ (eventually_defined DerivativeLaws.complex "x" (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) (0 : ℂ) rubi04_07_09Rule096TwoSecsExpansion.body (by simp [rubi04_07_09Rule096TwoSecsExpansion, IsDifferentiable, DerivativeLaws.complex, Defined, eval, Expr.varList, FieldInterpretation.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, Toolkit.complex_sin_one, Toolkit.complex_cos_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, Toolkit.complex_sin_two, Toolkit.complex_cos_two, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, Toolkit.complex_sin_three, Toolkit.complex_cos_three, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, Toolkit.complex_sin_four, Toolkit.complex_cos_four, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, Toolkit.complex_sin_five, Toolkit.complex_cos_five, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, Toolkit.complex_sin_six, Toolkit.complex_cos_six, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, Toolkit.complex_sin_seven, Toolkit.complex_cos_seven, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, Toolkit.complex_sin_eight, Toolkit.complex_cos_eight, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, Toolkit.complex_sin_nine, Toolkit.complex_cos_nine, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, Toolkit.complex_sin_ten, Toolkit.complex_cos_ten, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, Toolkit.complex_sin_eleven, Toolkit.complex_cos_eleven, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, Toolkit.complex_sin_twelve, Toolkit.complex_cos_twelve, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rubi04_07_09Rule096TwoSecsExpansion, Defined, eval, FieldInterpretation.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, Toolkit.complex_sin_one, Toolkit.complex_cos_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, Toolkit.complex_sin_two, Toolkit.complex_cos_two, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, Toolkit.complex_sin_three, Toolkit.complex_cos_three, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, Toolkit.complex_sin_four, Toolkit.complex_cos_four, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, Toolkit.complex_sin_five, Toolkit.complex_cos_five, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, Toolkit.complex_sin_six, Toolkit.complex_cos_six, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, Toolkit.complex_sin_seven, Toolkit.complex_cos_seven, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, Toolkit.complex_sin_eight, Toolkit.complex_cos_eight, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, Toolkit.complex_sin_nine, Toolkit.complex_cos_nine, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, Toolkit.complex_sin_ten, Toolkit.complex_cos_ten, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, Toolkit.complex_sin_eleven, Toolkit.complex_cos_eleven, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, Toolkit.complex_sin_twelve, Toolkit.complex_cos_twelve, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rubi04_07_09Rule096TwoSecsExpansion.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) "x" (0 : ℂ)))).getD 0)) ?_ ?_
  · simp [rubi04_07_09Rule096TwoSecsExpansion, Condition.Holds, Defined, eval, FieldInterpretation.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, Toolkit.complex_sin_one, Toolkit.complex_cos_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, Toolkit.complex_sin_two, Toolkit.complex_cos_two, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, Toolkit.complex_sin_three, Toolkit.complex_cos_three, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, Toolkit.complex_sin_four, Toolkit.complex_cos_four, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, Toolkit.complex_sin_five, Toolkit.complex_cos_five, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, Toolkit.complex_sin_six, Toolkit.complex_cos_six, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, Toolkit.complex_sin_seven, Toolkit.complex_cos_seven, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, Toolkit.complex_sin_eight, Toolkit.complex_cos_eight, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, Toolkit.complex_sin_nine, Toolkit.complex_cos_nine, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, Toolkit.complex_sin_ten, Toolkit.complex_cos_ten, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, Toolkit.complex_sin_eleven, Toolkit.complex_cos_eleven, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, Toolkit.complex_sin_twelve, Toolkit.complex_cos_twelve, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rubi04_07_09Rule096TwoSecsExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rubi04_07_09Rule096TwoSecsExpansion, Defined, eval, FieldInterpretation.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, assignmentWithIntegralValues] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, Toolkit.complex_sin_one, Toolkit.complex_cos_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, Toolkit.complex_sin_two, Toolkit.complex_cos_two, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, Toolkit.complex_sin_three, Toolkit.complex_cos_three, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, Toolkit.complex_sin_four, Toolkit.complex_cos_four, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, Toolkit.complex_sin_five, Toolkit.complex_cos_five, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, Toolkit.complex_sin_six, Toolkit.complex_cos_six, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, Toolkit.complex_sin_seven, Toolkit.complex_cos_seven, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, Toolkit.complex_sin_eight, Toolkit.complex_cos_eight, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, Toolkit.complex_sin_nine, Toolkit.complex_cos_nine, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, Toolkit.complex_sin_ten, Toolkit.complex_cos_ten, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, Toolkit.complex_sin_eleven, Toolkit.complex_cos_eleven, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, Toolkit.complex_sin_twelve, Toolkit.complex_cos_twelve, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_09Rule098TwoTansReduction_holds_real_integer_exponents : rubi04_07_09Rule098TwoTansReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule098TwoTansReduction.conditions rubi04_07_09Rule098TwoTansReduction.body rubi04_07_09Rule098TwoTansReduction.result rubi04_07_09Rule098TwoTansReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hbd : env "b" ^ 2 = env "d" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule098TwoTansReduction])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at h; linear_combination h
  have hne : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_07_09Rule098TwoTansReduction])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
    intro h0; apply h; linear_combination h0
  have hb0 : env "b" ≠ 0 := by
    intro h0; apply hne; rw [h0] at hbd ⊢; have : env "d" = 0 := by nlinarith
    rw [this]; ring
  have hd0 : env "d" ≠ 0 := by
    intro h0; apply hne; rw [h0] at hbd ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hK1 : (env "b" * env "c" + -(env "a" * env "d")) * (env "d")⁻¹ ≠ 0 :=
    mul_ne_zero (by intro h; apply hne; linear_combination h) (inv_ne_zero hd0)
  have hK2 : (env "b" * env "c" + -(env "a" * env "d")) * (env "b")⁻¹ ≠ 0 :=
    mul_ne_zero (by intro h; apply hne; linear_combination h) (inv_ne_zero hb0)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule098TwoTansReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule098TwoTansReduction, Defined, eval, FieldInterpretation.real, i2, im1, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢ <;>
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule098TwoTansReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    tauto
  · simp only [rubi04_07_09Rule098TwoTansReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_09Rule098TwoTansReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht hΦ ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (((hasDerivAt_id t).const_mul _).mul_const _).add ((hΦ.const_mul _).neg)
        | exact (((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ.const_mul _)
        | exact ((((hasDerivAt_id t).const_mul _).mul_const _).neg).add (hΦ.const_mul _)) ?_
    have hdb : env "d" = env "b" ∨ env "d" = -env "b" := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hbd with h | h
      · exact Or.inl h.symm
      · right; linear_combination h
    rcases hdb with hdb | hdb
    · try rw [hdb] at ht
      rw [hdb]
      have hδ : env "c" - env "a" ≠ 0 := by intro h; apply hne; rw [hdb]; linear_combination env "b" * h
      try rw [show (env "b" * env "c" + -(env "a" * env "b")) * (env "b")⁻¹ = env "c" - env "a" by field_simp; ring]
      rw [show env "c" + env "b" * t = (env "a" + env "b" * t) + (env "c" - env "a") by ring] at *
      have nC : Real.cos (env "a" + env "b" * t) ≠ 0 := ht.1
      have nCv : Real.cos ((env "a" + env "b" * t) + (env "c" - env "a")) ≠ 0 := by have := ht.2; rwa [show ((env "a" + env "b" * t) + (env "c" - env "a")) = (env "a" + env "b" * t) + (env "c" - env "a") by ring] at this
      simp only [Real.sin_add (env "a" + env "b" * t) (env "c" - env "a"), Real.cos_add (env "a" + env "b" * t) (env "c" - env "a")] at *
      have hr := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
      have hrD := Real.sin_sq_add_cos_sq (env "c" - env "a")
      generalize Real.sin (env "a" + env "b" * t) = S at *
      generalize Real.cos (env "a" + env "b" * t) = C at *
      generalize Real.sin (env "c" - env "a") = SD at *
      generalize Real.cos (env "c" - env "a") = CD at *
      have hD0 : CD * C - S * SD ≠ 0 := by
        intro h; first | exact nCv (by linear_combination h) | exact nSv (by linear_combination h) | exact nCv (by linear_combination -h) | exact nSv (by linear_combination -h)
      field_simp
      linear_combination (-CD) * hr + (0) * hrD
    · try rw [hdb] at ht
      rw [hdb]
      have hσ : env "a" + env "c" ≠ 0 := by intro h; apply hne; rw [hdb]; linear_combination env "b" * h
      try rw [show (env "b" * env "c" + -(env "a" * -env "b")) * (-env "b")⁻¹ = -(env "a" + env "c") by field_simp; ring]
      try rw [show (env "b" * env "c" + -(env "a" * -env "b")) * (env "b")⁻¹ = env "a" + env "c" by field_simp; ring]
      rw [show env "c" + -env "b" * t = (env "a" + env "c") - (env "a" + env "b" * t) by ring] at *
      have nC : Real.cos (env "a" + env "b" * t) ≠ 0 := ht.1
      have nCv : Real.cos ((env "a" + env "c") - (env "a" + env "b" * t)) ≠ 0 := by have := ht.2; rwa [show ((env "a" + env "c") - (env "a" + env "b" * t)) = (env "a" + env "c") - (env "a" + env "b" * t) by ring] at this
      simp only [Real.sin_sub (env "a" + env "c") (env "a" + env "b" * t), Real.cos_sub (env "a" + env "c") (env "a" + env "b" * t), Real.sin_neg, Real.cos_neg] at *
      have hr := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
      have hrD := Real.sin_sq_add_cos_sq (env "a" + env "c")
      generalize Real.sin (env "a" + env "b" * t) = S at *
      generalize Real.cos (env "a" + env "b" * t) = C at *
      generalize Real.sin (env "a" + env "c") = SD at *
      generalize Real.cos (env "a" + env "c") = CD at *
      field_simp
      linear_combination (CD) * hr + (0) * hrD

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 0, b = d = 1, c = π and the other metavariables 0 the conditions hold and the integrand is defined near x = 0, but the result contains csc((b c - a d)/d) = csc(π), which is not defined (Lean theorem rubi479r94_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rubi04_07_09Rule096TwoSecsExpansion_not_holds_real_integer_exponents : ¬ rubi04_07_09Rule096TwoSecsExpansion.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule096TwoSecsExpansion.conditions rubi04_07_09Rule096TwoSecsExpansion.body rubi04_07_09Rule096TwoSecsExpansion.result rubi04_07_09Rule096TwoSecsExpansion.integrals
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h0 : Real.cos (0 : ℝ) ≠ 0 := by simp
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ), Real.cos v ≠ 0 :=
    (Real.continuous_cos.continuousAt).eventually_ne h0
  refine not_reductionHolds_of_result_undefined (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) (0 : ℝ) ?_ ?_
    (fun h w => w * (((rubi04_07_09Rule096TwoSecsExpansion.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) "x" (0 : ℝ)))).getD 0)) ?_ ?_
  · simp [rubi04_07_09Rule096TwoSecsExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1, Real.pi_ne_zero]
  · filter_upwards [hev] with v hv
    simp [rubi04_07_09Rule096TwoSecsExpansion, Defined, eval, FieldInterpretation.real, i2, im1]
    first
      | (exact ⟨hv, by rw [add_comm, Real.cos_add_pi]; simpa using hv⟩)
      | (refine ⟨hv, ?_⟩; rw [add_comm, Real.cos_add_pi]; simpa using hv)
  · simp only [rubi04_07_09Rule096TwoSecsExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    exact ⟨hasDerivAt_mul_const _, hasDerivAt_mul_const _⟩
  · intro h
    simp [rubi04_07_09Rule096TwoSecsExpansion, Defined, eval, FieldInterpretation.real, i2, im1, assignmentWithIntegralValues] at h

/-- counterexample: at a = 0, b = d = 1, c = π and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result contains csc((b c - a d)/b) = csc(π), which is not defined (Lean theorem rubi479r95_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rubi04_07_09Rule097TwoCscsExpansion_not_holds_real_integer_exponents : ¬ rubi04_07_09Rule097TwoCscsExpansion.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule097TwoCscsExpansion.conditions rubi04_07_09Rule097TwoCscsExpansion.body rubi04_07_09Rule097TwoCscsExpansion.result rubi04_07_09Rule097TwoCscsExpansion.integrals
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h0 : Real.sin (1 : ℝ) ≠ 0 := by exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'
  have hev : ∀ᶠ v in 𝓝 (1 : ℝ), Real.sin v ≠ 0 :=
    (Real.continuous_sin.continuousAt).eventually_ne h0
  refine not_reductionHolds_of_result_undefined (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) (1 : ℝ) ?_ ?_
    (fun h w => w * (((rubi04_07_09Rule097TwoCscsExpansion.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rubi04_07_09Rule097TwoCscsExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1, Real.pi_ne_zero]
  · filter_upwards [hev] with v hv
    simp [rubi04_07_09Rule097TwoCscsExpansion, Defined, eval, FieldInterpretation.real, i2, im1]
    first
      | (exact ⟨hv, by rw [add_comm, Real.sin_add_pi]; simpa using hv⟩)
      | (refine ⟨hv, ?_⟩; rw [add_comm, Real.sin_add_pi]; simpa using hv)
  · simp only [rubi04_07_09Rule097TwoCscsExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    exact ⟨hasDerivAt_mul_const _, hasDerivAt_mul_const _⟩
  · intro h
    simp [rubi04_07_09Rule097TwoCscsExpansion, Defined, eval, FieldInterpretation.real, i2, im1, assignmentWithIntegralValues] at h

end

end OSR.Rubi
