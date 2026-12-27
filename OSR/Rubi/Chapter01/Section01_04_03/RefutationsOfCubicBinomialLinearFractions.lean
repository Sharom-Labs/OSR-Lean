module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063
import Mathlib.Analysis.Complex.Polynomial.Basic
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def cubicCutSlope : ℂ := -1 / 2 + ComplexFunctions.sqrt 3 * Complex.I

private theorem cubicCutSlope_im_cube : (cubicCutSlope ^ 3).im ≠ 0 := by
  let r := Real.sqrt 3
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < r := Real.sqrt_pos.2 (by norm_num)
  norm_num [cubicCutSlope, complex_sqrt_three, ← show Real.sqrt 3 = r from rfl,
    pow_succ, Complex.mul_re, Complex.mul_im]
  nlinarith [congrArg (fun t : ℝ => t * r) hr]

private theorem exists_cubic_cut_sample : ∃ c x : ℂ, c ≠ 0 ∧ c + x ≠ 0 ∧
    2 * c ^ 3 + x ^ 3 = 1 ∧ 2 * c + x = cubicCutSlope := by
  open Polynomial in
  let P : ℂ[X] := C (-6) * X ^ 3 + C (12 * cubicCutSlope) * X ^ 2 -
    C (6 * cubicCutSlope ^ 2) * X + C (cubicCutSlope ^ 3 - 1)
  have hp : P.degree ≠ 0 := by
    intro hz
    have hP := Polynomial.eq_C_of_degree_le_zero hz.le
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff 3) hP
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at hc
    norm_num at hc
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P hp
  have he : 2 * c ^ 3 + (cubicCutSlope - 2 * c) ^ 3 = 1 := by
    simp [P, Polynomial.IsRoot.def] at hc
    linear_combination hc
  refine ⟨c, cubicCutSlope - 2 * c, ?_, ?_, he, by ring⟩
  · intro h
    rw [h] at he
    norm_num at he
    exact cubicCutSlope_im_cube (by rw [he]; norm_num)
  · intro h
    have hc' : cubicCutSlope = c := by linear_combination h
    rw [← hc'] at he
    have hreal : cubicCutSlope ^ 3 = (1 : ℂ) := by linear_combination he
    exact cubicCutSlope_im_cube (by rw [hreal]; norm_num)

private theorem cubicCutSlope_arctan :
    ¬1 + ((1 + 2 * cubicCutSlope) * (ComplexFunctions.sqrt 3)⁻¹) ^ 2 ∈ Complex.slitPlane := by
  have hr : ComplexFunctions.sqrt (3 : ℂ) ≠ 0 := complex_sqrt_three_ne_zero
  have he : (1 + 2 * cubicCutSlope) * (ComplexFunctions.sqrt 3)⁻¹ = 2 * Complex.I := by
    unfold cubicCutSlope
    field_simp
    ring
  rw [he, mul_pow, Complex.I_sq]
  norm_num [Complex.mem_slitPlane_iff]

/-- Choose `b = d = 1`, `a = 2 c³`, `a + x³ = 1` and
`2 c + x = -1/2 + i√3`. The varying arctangent then has argument `2i`. -/
theorem rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_not_holds_complex :
    ¬rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨c, x, hc, hx, hp, harg⟩ := exists_cubic_cut_sample
  let env : String → ℂ := fun s => if s = "a" then 2 * c ^ 3 else if s = "c" then c else if s = "e" then -c else 1
  have hK : rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, env, Complex.cpow_neg_one, Complex.cpow_ofNat, Complex.mem_slitPlane_iff]
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_holdsForAllExponents_of_result_not_defined rfl rfl env hK x ?_ ?_ fun bad => ?_
  · simp only [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, pr, Complex.cpow_ofNat, hc]
  · have c1 : ContinuousAt (fun v : ℂ => 2 * c ^ 3 + v ^ 3) x := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => c + v) x := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by change 2 * c ^ 3 + x ^ 3 ∈ Complex.slitPlane; rw [hp]; norm_num [Complex.mem_slitPlane_iff])),
      c2.eventually_ne hx] with v hv hL
    simp only [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
      exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff,
      or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, one_mul, mul_one, true_and, and_true,
      true_or, env, String.reduceEq, ite_true, ite_false]
    exact ⟨hv, Or.inr (mul_ne_zero hL (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hv))))⟩
  · simp only [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm] at bad
    read_rule at bad
    simp only [pr, pn, sq, ad, Complex.cpow_neg_one, Complex.cpow_ofNat, env, String.reduceEq, ite_true, ite_false,
      one_mul, mul_one, hp, Complex.one_cpow, inv_one, harg] at bad
    simp only [cubicCutSlope_arctan, and_false, false_and] at bad

/-- Choose `b = d = 1`, `a = 2 c³`, `a + x³ = 1` and
`2 c + x = -1/2 + i√3`. The varying arctangent then has argument `2i`. -/
theorem rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm_not_holds_complex :
    ¬rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨c, x, hc, hx, hp, harg⟩ := exists_cubic_cut_sample
  let env : String → ℂ := fun s => if s = "a" then 2 * c ^ 3 else if s = "c" then c else if s = "e" then -c else 1
  have hK : rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm, env, Complex.cpow_neg_one, Complex.cpow_ofNat, Complex.mem_slitPlane_iff]
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_holdsForAllExponents_of_result_not_defined rfl rfl env hK x ?_ ?_ fun bad => ?_
  · simp only [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, pr, Complex.cpow_ofNat, hc]
  · have c1 : ContinuousAt (fun v : ℂ => 2 * c ^ 3 + v ^ 3) x := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => c + v) x := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by change 2 * c ^ 3 + x ^ 3 ∈ Complex.slitPlane; rw [hp]; norm_num [Complex.mem_slitPlane_iff])),
      c2.eventually_ne hx] with v hv hL
    simp only [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
      exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff,
      or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, one_mul, mul_one, true_and, and_true,
      true_or, env, String.reduceEq, ite_true, ite_false]
    exact ⟨hv, Or.inr (mul_ne_zero hL (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hv))))⟩
  · simp only [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm] at bad
    read_rule at bad
    simp only [pr, pn, sq, ad, Complex.cpow_neg_one, Complex.cpow_ofNat, env, String.reduceEq, ite_true, ite_false,
      one_mul, mul_one, hp, Complex.one_cpow, inv_one, harg] at bad
    simp only [cubicCutSlope_arctan, and_false, false_and] at bad

private def firstCubicCutSlope : ℂ := (1 - 2 * ComplexFunctions.sqrt 3 * Complex.I) / (2 : ℂ) ^ ((3 : ℂ)⁻¹)

private theorem firstCubicCutSlope_im_cube : (firstCubicCutSlope ^ 3).im ≠ 0 := by
  let r := Real.sqrt 3
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hk : ((2 : ℂ) ^ ((3 : ℂ)⁻¹)) ^ (3 : ℕ) = 2 := Complex.cpow_ofNat_inv_pow 2 3
  unfold firstCubicCutSlope
  rw [div_pow, hk]
  norm_num [complex_sqrt_three, ← show Real.sqrt 3 = r from rfl, div_eq_mul_inv,
    Complex.inv_re, Complex.inv_im, pow_succ, Complex.mul_re, Complex.mul_im]
  nlinarith [congrArg (fun t : ℝ => t * r) hr]

private theorem exists_first_cubic_cut_sample : ∃ c x : ℂ, c ≠ 0 ∧ c + x ≠ 0 ∧
    -c ^ 3 + x ^ 3 = 1 ∧ c - x = firstCubicCutSlope := by
  open Polynomial in
  let P : ℂ[X] := C (-3 * firstCubicCutSlope) * X ^ 2 - C (3 * firstCubicCutSlope ^ 2) * X - C (firstCubicCutSlope ^ 3 + 1)
  have hk : firstCubicCutSlope ≠ 0 := by
    intro h
    exact firstCubicCutSlope_im_cube (by rw [h]; norm_num)
  have hp : P.degree ≠ 0 := by
    intro hz
    have hP := Polynomial.eq_C_of_degree_le_zero hz.le
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff 2) hP
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at hc
    exact hk (by norm_num at hc; exact hc)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P hp
  have he : -(x + firstCubicCutSlope) ^ 3 + x ^ 3 = 1 := by
    simp [P, Polynomial.IsRoot.def] at hx
    linear_combination hx
  refine ⟨x + firstCubicCutSlope, x, ?_, ?_, he, by ring⟩
  · intro h
    rw [h] at he
    norm_num at he
    have hreal : firstCubicCutSlope ^ 3 = (-1 : ℂ) := by
      rw [show firstCubicCutSlope = -x by linear_combination h, neg_pow]; norm_num [he]
    exact firstCubicCutSlope_im_cube (by rw [hreal]; norm_num)
  · intro h
    have hk' : firstCubicCutSlope = -2 * x := by linear_combination h
    rw [hk'] at he
    have hreal : firstCubicCutSlope ^ 3 = (-4 : ℂ) := by rw [hk']; linear_combination -4 * he
    exact firstCubicCutSlope_im_cube (by rw [hreal]; norm_num)

private theorem firstCubicCutSlope_arctan :
    ¬1 + ((1 + -(2 : ℂ) ^ ((3 : ℂ)⁻¹) * firstCubicCutSlope) * (ComplexFunctions.sqrt 3)⁻¹) ^ 2 ∈ Complex.slitPlane := by
  have hr : ComplexFunctions.sqrt (3 : ℂ) ≠ 0 := complex_sqrt_three_ne_zero
  have h2 : (2 : ℂ) ^ ((3 : ℂ)⁻¹) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have he : (1 + -(2 : ℂ) ^ ((3 : ℂ)⁻¹) * firstCubicCutSlope) * (ComplexFunctions.sqrt 3)⁻¹ = 2 * Complex.I := by
    unfold firstCubicCutSlope
    field_simp
    ring
  rw [he, mul_pow, Complex.I_sq]
  norm_num [Complex.mem_slitPlane_iff]

/-- Choose `b = d = 1`, `a = −c³`, `a + x³ = 1` and
`c − x = (1 − 2i√3)/∛2`. The varying arctangent then has argument `2i`. -/
theorem rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_not_holds_complex :
    ¬rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨c, x, hc, hx, hp, harg⟩ := exists_first_cubic_cut_sample
  let env : String → ℂ := fun s => if s = "a" then -c ^ 3 else if s = "c" then c else 1
  have hK : rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, env, Complex.cpow_neg_one, Complex.cpow_ofNat, Complex.mem_slitPlane_iff]
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_holdsForAllExponents_of_result_not_defined rfl rfl env hK x ?_ ?_ fun bad => ?_
  · simp only [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, pr, Complex.cpow_ofNat, hc, add_neg_cancel]
  · have c1 : ContinuousAt (fun v : ℂ => -c ^ 3 + v ^ 3) x := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => c + v) x := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by change -c ^ 3 + x ^ 3 ∈ Complex.slitPlane; rw [hp]; norm_num [Complex.mem_slitPlane_iff])),
      c2.eventually_ne hx] with v hv hL
    simp only [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
      exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff,
      or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, one_mul, mul_one, true_and, and_true,
      true_or, env, String.reduceEq, ite_true, ite_false]
    exact ⟨hv, Or.inr (mul_ne_zero hL (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hv))))⟩
  · simp only [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm] at bad
    read_rule at bad
    simp only [pr, pn, sq, ad, Complex.cpow_neg_one, Complex.cpow_ofNat, env, String.reduceEq, ite_true, ite_false,
      one_mul, mul_one, hp, Complex.one_cpow, inv_one, ← sub_eq_add_neg, harg, neg_one_mul] at bad
    simp only [firstCubicCutSlope_arctan, and_false, false_and] at bad

end OSR.Rubi
