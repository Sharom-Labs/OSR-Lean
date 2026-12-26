module

public import OSR.HeadSemantics
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexCubeRootQuadratic
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.SubstitutionDomain

/-!
# `1/((a + b x²)^(1/3) (c + d x²))` with `b c = -3 a d` and `b/a > 0`

The closed form with two inverse hyperbolic tangents holds over ℂ off the cuts of its inverse tangents, and fails where `x = 0`.
-/

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- `b c ≠ a d`, `b c = -3 a d`, `b/a > 0`, the parameters are not 0, and `a^(1/3)` is defined. -/
def cubeRootQuadraticConditions : List Condition := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.var "d"))) (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .defined (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))]

/-- `1/((a + b x²)^(1/3) (c + d x²))`. -/
def cubeRootQuadraticIntegrand : Expr := (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1))))

/-- The closed form of the integral. -/
def cubeRootQuadraticArctanhForm : Expr := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.app1 .arctanh (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .root (.int 3) (.int 2))) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .add (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .root (.int 3) (.int 2))) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "d")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "d")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x")) (.pow (.app2 .add (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "d")) (.int (-1)))))

/-- One plus or minus the squares of the arguments of the inverse tangents. -/
def cubeRootQuadraticCuts : List Expr := [.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .add (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x")) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x")) (.pow (.app2 .add (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.int (-1)))) (.int 2))]

theorem cube_root_quadratic_arctanh_form_cuts_are_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cubeRootQuadraticConditions cubeRootQuadraticIntegrand cubeRootQuadraticCuts := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [cubeRootQuadraticConditions, cubeRootQuadraticIntegrand, cubeRootQuadraticArctanhForm, cubeRootQuadraticCuts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, -, ⟨-, hm1, -, hm2⟩, a0, b0, -, d0, ha⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : env "b" * (env "a")⁻¹ ∈ Complex.slitPlane := .inl hm2
  obtain ⟨k0, hne, v1, v2, v3, v4⟩ := principal_cube_root_quadratic_minus_three_varies (δ := -1) (k := ComplexFunctions.sqrt (env "b" * (env "a")⁻¹))
    (t := t) (by norm_num) (by rw [complex_sqrt_sq]; field_simp) ha b0 (hF.mono fun v hv => hv.1)
  have A0 : env "a" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl a0)
  rcases he with rfl | rfl | rfl | rfl
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one] using v1⟩
    filter_upwards [hne] with v hv
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, hm, k0, hv.1, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, ← sub_eq_add_neg] using v2⟩
    filter_upwards [hne, nhdsWithin_le_nhds hF] with v hv hu
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, ha, hm, k0, A0, hu.1, hv.1, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one] using v3⟩
    filter_upwards [hne] with v hv
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, hm, not_false_eq_true, true_or, true_and]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one] using v4⟩
    filter_upwards [hne, nhdsWithin_le_nhds hF] with v hv hu
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, ha, hm, hu.1, hv.2, not_false_eq_true, true_or, true_and]

theorem cube_root_quadratic_arctanh_form_holds_away_from_branch_cuts {r : CalculusRule} (hs : r.shape = .antideriv) (hx : r.x = "x") (hb : r.body = cubeRootQuadraticIntegrand)
    (hr : r.result = cubeRootQuadraticArctanhForm) (hc : r.conditions = cubeRootQuadraticConditions)
    (he : r.excluded = []) (ho : r.offCutComplex = cubeRootQuadraticCuts) : r.HoldsForAllExponentsWithHeads [] .complex := by
  cases r
  dsimp only at hs hx hb hr hc he ho
  subst hs hx hb hr hc he ho
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [cubeRootQuadraticCuts]) (by simp [AllHeadsHaveMeaning])
    cube_root_quadratic_arctanh_form_cuts_are_thin fun E env hc t hF hC => ?_
  simp only [cubeRootQuadraticConditions, cubeRootQuadraticIntegrand, cubeRootQuadraticArctanhForm, cubeRootQuadraticCuts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨-, hc, ⟨-, hm1, -, hm2⟩, a0, b0, -, d0, ha⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : env "b" * (env "a")⁻¹ ∈ Complex.slitPlane := .inl hm2
  have k2 := complex_sqrt_sq (env "b" * (env "a")⁻¹)
  generalize ComplexFunctions.sqrt (env "b" * (env "a")⁻¹) = k at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have A0 : a ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl a0)
  have B0 : (2 : ℂ) ^ (2 * 3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl two_ne_zero)
  have r0 := complex_sqrt_three_ne_zero
  have two0 : (2 : ℂ) ≠ 0 := two_ne_zero
  have six0 : (6 : ℂ) ≠ 0 := by norm_num
  simp only [hm, ha, a0, A0, B0, d0, r0, two0, six0, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_false, false_or] at hC ⊢
  refine ⟨?_, ?_⟩
  · filter_upwards [hC] with v ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨h1.1, fd _ h1.2⟩, h2.1, fd _ h2.2⟩, h3⟩, h4, h5⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hC.self_of_nhds
    obtain ⟨hu, hJ⟩ := hF.self_of_nhds
    have D := hasDerivAt_principal_cube_root_quadratic_minus_three (δ := -1) hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq (by simpa using hasDerivAt_complex_arctan_one_add_one_mul_sq) (by norm_num) (by rw [k2]; field_simp)
      ha b0 d0 hc hu (right_ne_zero_of_mul hJ) (not_or.1 h1.1).2 h4.2 (by simpa using h1.2) (by simpa [← sub_eq_add_neg] using h2.2) (by simpa using h3)
      (by simpa using h5)
    refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp only [neg_mul, one_mul, neg_neg, ← sub_eq_add_neg]
    try ring

/-- The closed form fails over ℝ at `a = b = d = 1`, `c = -3`: the integrand is defined near `x = 0`, and the printed result
divides by `x`. -/
theorem cube_root_quadratic_arctanh_form_not_holds_real {r : CalculusRule} (hs : r.shape = .antideriv) (hx : r.x = "x") (hb : r.body = cubeRootQuadraticIntegrand)
    (hr : r.result = cubeRootQuadraticArctanhForm)
    (hc : r.conditions = cubeRootQuadraticConditions.dropLast) : ¬r.HoldsForAllExponents .real := by
  cases r
  dsimp only at hs hx hb hr hc
  subst hs hx hb hr hc
  obtain ⟨pr, pn, toInt, lt, p3, p4⟩ := root_quadratic_readings_real
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "c" then -3 else 1) 0 ?_ ?_ fun h => ?_
  · norm_num [cubeRootQuadraticConditions, cubeRootQuadraticIntegrand, List.dropLast, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Real.rpow_neg_one]
  · dsimp only [cubeRootQuadraticIntegrand, cubeRootQuadraticArctanhForm]
    read_rule
    simp only [pr, pn, toInt, p3, Real.rpow_neg_one, Real.rpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff,
      exists_int_eq_two_iff, inv_three_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_pos_and_ne_zero (1) (show (-3 : ℝ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    rw [one_mul] at h1; exact ⟨h1, mul_ne_zero (Real.rpow_pos_of_pos h1 _).ne' h2⟩
  · dsimp only [cubeRootQuadraticIntegrand, cubeRootQuadraticArctanhForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, not_true_eq_false, or_self, and_false, false_and] at h

/-- The closed form fails over ℂ at `a = b = d = 1`, `c = -3`: the integrand is defined near `x = 0`, and the printed result
divides by `x`. -/
theorem cube_root_quadratic_arctanh_form_not_holds_complex {r : CalculusRule} (hs : r.shape = .antideriv) (hx : r.x = "x") (hb : r.body = cubeRootQuadraticIntegrand)
    (hr : r.result = cubeRootQuadraticArctanhForm)
    (hc : r.conditions = cubeRootQuadraticConditions.dropLast) : ¬r.HoldsForAllExponents .complex := by
  cases r
  dsimp only at hs hx hb hr hc
  subst hs hx hb hr hc
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have pd := complexWithHeads_powDefined_third_iff .none
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "c" then -3 else 1) 0 ?_ ?_ fun h => ?_
  · norm_num [cubeRootQuadraticConditions, cubeRootQuadraticIntegrand, List.dropLast, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [cubeRootQuadraticIntegrand, cubeRootQuadraticArctanhForm]
    read_rule
    simp only [pr, pn, toInt, pd, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
      exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_three_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_mem_slitPlane_and_ne_zero (1) (show (-3 : ℂ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    rw [one_mul] at h1; exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩
  · dsimp only [cubeRootQuadraticIntegrand, cubeRootQuadraticArctanhForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, not_true_eq_false, or_self, and_false, false_and] at h

end OSR.Rubi
