module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRules041To048ByExpansion -- shake: keep (the layout also exports the real counterexamples)

import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem cubic_sqrt_three_bounds : 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 7 / 4 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private theorem no_arctanh_ofReal_outside {v : ℝ} (hv : v ≤ -1 ∨ 1 ≤ v) :
    ¬(FieldInterpretation.complex.withHeadInterpretation .none).fnDefined .arctanh (v : ℂ) := by
  rintro ⟨h₁, h₂⟩
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_mem_slitPlane] at h₁
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane] at h₂
  rcases hv with hv | hv <;> linarith

/-- At `a = b = 1`, `d = 1`, `c = 10 + 6√3`, and `x = 0`, the input
is defined but a varying inverse hyperbolic tangent is on its cut. -/
theorem rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_not_holds_complex : ¬rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  let R := Real.sqrt 3
  have h3 : ((R : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hpos : 0 < R := lt_trans (by norm_num) cubic_sqrt_three_bounds.1
  let env : String → ℂ := fun s => if s = "c" then 10 + 6 * (R : ℂ) else 1
  have he : (1 * (10 + 6 * (R : ℂ)) + -1 * 10 * 1 * 1) *
      (6 * 1 * 1)⁻¹ = (R : ℂ) := by ring
  have hK : rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm, env, Complex.cpow_neg_one, Complex.cpow_ofNat,
      Complex.mem_slitPlane_iff, R, Complex.mul_re, Complex.mul_im, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  refine not_holdsForAllExponents_of_result_not_defined rfl rfl env hK 0 ?_ ?_ fun h => ?_
  · dsimp only [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, one_mul, true_or, true_and, and_true]
    simp only [env, String.reduceEq, ite_true, ite_false, true_or, false_or]
    have hp : (0 : ℂ) ≠ 10 + 6 * (R : ℂ) := by
      intro hh; have hh' := congrArg Complex.re hh
      norm_num [Complex.mul_re] at hh'; linarith
    refine ⟨?_, ?_, by norm_num, Ne.symm hp, by norm_num, by norm_num⟩
    · intro hh
      have hh' := congrArg Complex.re hh
      norm_num [Complex.mul_re] at hh'; linarith
    · linear_combination 36 * h3
  · dsimp only [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, one_mul, true_or, true_and, and_true, or_self]
    simp only [env, String.reduceEq, ite_true, ite_false, true_or, false_or, one_mul]
    have c1 : ContinuousAt (fun v : ℂ => 1 + v ^ 3) 0 := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 10 + 6 * (R : ℂ) + v ^ 3) 0 := by fun_prop
    have hne : (10 + 6 * (R : ℂ) + 0 ^ 3 : ℂ) ≠ 0 := by
      intro hh; have hh' := congrArg Complex.re hh
      norm_num [Complex.mul_re] at hh'
      linarith [cubic_sqrt_three_bounds.2]
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])), c2.eventually_ne hne] with v h1 h2
    exact ⟨.inl h1, mul_ne_zero h2 (fun hz => Complex.slitPlane_ne_zero h1 ((complex_sqrt_eq_zero _).1 hz))⟩
  · dsimp only [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm] at h
    read_rule at h
    simp only [pr, pn, toInt, sq, sr, ad, Complex.cpow_neg_one, Complex.cpow_ofNat, env,
      String.reduceEq, ite_true, ite_false, true_or, false_or, one_mul, mul_one] at h
    have hT := h.2.1.2
    norm_num [he, complex_sqrt_one] at hT
    have hE : (6 : ℂ) * (R : ℂ) * (1 / 6) = R := by ring
    have harg : ComplexFunctions.sqrt (R : ℂ) * (1 + (R : ℂ)) * (ComplexFunctions.sqrt 2)⁻¹ =
        ((Real.sqrt R * (1 + R) * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [complex_sqrt_ofReal hpos.le, complex_sqrt_two_eq_ofReal_sqrt_two]
      push_cast
      rfl
    rw [hE, harg] at hT
    apply no_arctanh_ofReal_outside (Or.inr ?_) hT.2
    have h1 : 1 < Real.sqrt R := by rw [Real.lt_sqrt (by norm_num)]; simpa using cubic_sqrt_three_bounds.1
    have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    nlinarith [cubic_sqrt_three_bounds.1, mul_pos (sub_pos.mpr h1) (show 0 < 1 + R by linarith)]

/-- At `a = b = -1`, `d = 1`, `c = 10 + 6√3`, and `x = (-6)`, the input
is defined but a varying inverse hyperbolic tangent is on its cut. -/
theorem rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_not_holds_complex : ¬rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  let R := Real.sqrt 3
  have h3 : ((R : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hpos : 0 < R := lt_trans (by norm_num) cubic_sqrt_three_bounds.1
  let env : String → ℂ := fun s => if s = "a" ∨ s = "b" then -1 else if s = "c" then 10 + 6 * (R : ℂ) else 1
  have he : (-1 * (10 + 6 * (R : ℂ)) + -1 * 10 * -1 * 1) *
      (6 * -1 * 1)⁻¹ = (R : ℂ) := by ring
  have hK : rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm, env, Complex.cpow_neg_one, Complex.cpow_ofNat,
      Complex.mem_slitPlane_iff, R, Complex.mul_re, Complex.mul_im, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  refine not_holdsForAllExponents_of_result_not_defined rfl rfl env hK (-6) ?_ ?_ fun h => ?_
  · dsimp only [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, one_mul, true_or, true_and, and_true]
    simp only [env, String.reduceEq, ite_true, ite_false, true_or, false_or]
    have hp : (0 : ℂ) ≠ 10 + 6 * (R : ℂ) := by
      intro hh; have hh' := congrArg Complex.re hh
      norm_num [Complex.mul_re] at hh'; linarith
    refine ⟨?_, ?_, by norm_num, Ne.symm hp, by norm_num, by norm_num⟩
    · intro hh
      have hh' := congrArg Complex.re hh
      norm_num [Complex.mul_re] at hh'; linarith
    · linear_combination 36 * h3
  · dsimp only [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, one_mul, true_or, true_and, and_true, or_self]
    simp only [env, String.reduceEq, ite_true, ite_false, true_or, false_or, one_mul]
    have c1 : ContinuousAt (fun v : ℂ => -1 + -1 * v ^ 3) (-6) := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 10 + 6 * (R : ℂ) + v ^ 3) (-6) := by fun_prop
    have hne : (10 + 6 * (R : ℂ) + (-6) ^ 3 : ℂ) ≠ 0 := by
      intro hh; have hh' := congrArg Complex.re hh
      norm_num [Complex.mul_re] at hh'
      linarith [cubic_sqrt_three_bounds.2]
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])), c2.eventually_ne hne] with v h1 h2
    exact ⟨.inl h1, mul_ne_zero h2 (fun hz => Complex.slitPlane_ne_zero h1 ((complex_sqrt_eq_zero _).1 hz))⟩
  · dsimp only [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm] at h
    read_rule at h
    simp only [pr, pn, toInt, sq, sr, ad, Complex.cpow_neg_one, Complex.cpow_ofNat, env,
      String.reduceEq, ite_true, ite_false, true_or, false_or, one_mul, mul_one] at h
    have hT := h.1.1.1.1.2.2
    norm_num [he, complex_sqrt_one] at hT
    have hE : (6 : ℂ) * (R : ℂ) * (1 / 6) = R := by ring
    have hpow : (R : ℂ) ^ (3 / 2 : ℂ) = ((Real.sqrt R ^ 3 : ℝ) : ℂ) := by
      rw [div_eq_mul_inv, Complex.cpow_ofNat_mul, ← ComplexFunctions.sqrt,
        complex_sqrt_ofReal hpos.le, Complex.ofReal_pow]
    have harg : (1 - (R : ℂ)) * ComplexFunctions.sqrt 215 *
        (ComplexFunctions.sqrt 2 * (R : ℂ) ^ (3 / 2 : ℂ))⁻¹ =
        (((1 - R) * Real.sqrt 215 * (Real.sqrt 2 * Real.sqrt R ^ 3)⁻¹ : ℝ) : ℂ) := by
      rw [hpow, complex_sqrt_two_eq_ofReal_sqrt_two, show ComplexFunctions.sqrt (215 : ℂ) =
        ((Real.sqrt 215 : ℝ) : ℂ) by exact_mod_cast complex_sqrt_ofReal (r := 215) (by norm_num)]
      push_cast
      rfl
    rw [hE, ← mul_inv, ← sub_eq_add_neg, mul_comm ((R : ℂ) ^ (3 / 2 : ℂ)), harg] at hT
    apply no_arctanh_ofReal_outside (Or.inl ?_) hT
    have hs : 0 < Real.sqrt R := Real.sqrt_pos.2 hpos
    have hm : 3 / 2 < R := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs' : Real.sqrt R < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith [cubic_sqrt_three_bounds.2]
    have h215 : 14 < Real.sqrt 215 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hd : 0 < Real.sqrt 2 * Real.sqrt R ^ 3 := by positivity
    have hd' : Real.sqrt 2 * Real.sqrt R ^ 3 ≤ 2 * (3 / 2 : ℝ) ^ 3 := by gcongr
    have hb : (1 / 2 : ℝ) * 14 ≤ (R - 1) * Real.sqrt 215 := by gcongr <;> linarith
    rw [← div_eq_mul_inv, div_le_iff₀ hd]
    linarith

end OSR.Rubi
