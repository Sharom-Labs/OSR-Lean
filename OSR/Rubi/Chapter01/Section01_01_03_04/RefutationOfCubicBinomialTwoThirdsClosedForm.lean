module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SubstitutionDomain

import OSR.Toolkit.ComplexSquareRoots import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- At `x = -1/2 + i√3`, set `a = (1 - x³)/(1 + x³)`, `b = 1 + a`, and `c = d = 1`. The first input binomial is
`1` but the inverse tangent argument in the printed result lies on its cut. -/
theorem rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm_not_holds_complex :
    ¬rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  let R : ℂ := ComplexFunctions.sqrt 3
  have hR : R ^ 2 = 3 := Complex.cpow_ofNat_inv_pow 3 2
  have hn : R ≠ 0 := complex_sqrt_three_ne_zero
  let t : ℂ := -(1 / 2) + Complex.I * R
  have ht : t ^ 3 = (35 / 8) - (9 / 4) * Complex.I * R := by
    dsimp [t]
    have hI := Complex.I_sq
    linear_combination (-3 / 2 * Complex.I ^ 2 + Complex.I ^ 3 * R) * hR + (-9 / 2 + 3 * Complex.I * R) * hI
  have htRe : (t ^ 3).re = 35 / 8 := by
    rw [ht]
    norm_num [R, complex_sqrt_three, Complex.mul_re, Complex.mul_im]
  have hu : 1 + t ^ 3 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num [htRe] at hh
  let a : ℂ := (1 - t ^ 3) / (1 + t ^ 3)
  let env : String → ℂ := fun s => if s = "a" then a else if s = "b" then 1 + a else 1
  have ha : a ≠ 0 := by
    apply div_ne_zero _ hu
    intro h
    have hh := congrArg Complex.re h
    norm_num [htRe] at hh
  have hbase : a + (1 + a) * t ^ 3 = 1 := by
    dsimp [a]
    field_simp [hu]
    ring
  have hb : 1 + a ≠ 0 := by
    intro h
    rw [h, zero_mul, add_zero] at hbase
    rw [hbase] at h
    norm_num at h
  have hD : 1 + a + -a = 1 := by ring
  have hK : rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm, env, Complex.cpow_neg_one, hD, Complex.mem_slitPlane_iff]
  have hh : ∀ᶠ x : ℂ in 𝓝 t, a + (1 + a) * x ^ 3 ∈ Complex.slitPlane := by
    apply (show ContinuousAt (fun x : ℂ => a + (1 + a) * x^3) t by fun_prop).eventually_mem
    apply Complex.isOpen_slitPlane.mem_nhds
    simp [hbase]
  have hh' := (show ContinuousAt (fun x : ℂ => 1 + x^3) t by fun_prop).eventually_ne hu
  refine not_holdsForAllExponents_of_result_not_defined rfl rfl env hK t ?_ ?_ fun h => ?_
  · simp only [rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, ha, hb, hD]
  · dsimp only [rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
      three_mem_slitPlane, sq, sr, ac, ad, ln, ld, true_or, true_and, and_true, or_self, env, String.reduceEq, ite_true, ite_false, one_mul]
    filter_upwards [hh, hh'] with v hv hv'
    exact ⟨hv, mul_ne_zero (pow_ne_zero 2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hv)))) hv'⟩
  · dsimp only [rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm] at h
    read_rule at h
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
      three_mem_slitPlane, sq, sr, ac, ad, ln, ld, true_or, true_and, and_true, or_self, env,
      String.reduceEq, ite_true, ite_false, one_mul, hbase, hD, neg_mul, Complex.one_cpow, inv_one, mul_one] at h
    have harg : (1 + 2 * t) * R⁻¹ = 2 * Complex.I := by
      dsimp [t]
      field_simp [hn]
      ring
    simp only [← show ComplexFunctions.sqrt 3 = R from rfl] at harg
    rw [harg, mul_pow, Complex.I_sq] at h
    norm_num [Complex.mem_slitPlane_iff] at h

end OSR.Rubi
