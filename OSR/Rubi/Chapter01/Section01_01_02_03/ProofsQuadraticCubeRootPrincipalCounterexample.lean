module

public import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules019To025WithPowersOfQuadraticBinomial -- shake: keep (older rule theorems are part of this layout entry)
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.Rubi.Chapter01.Section01_01_02_03.Lemmas.CubeRootQuadraticArctanhForm
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SubstitutionDomain

/-! # The pole of the printed quadratic cube-root primitive -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- At `a = b = d = 1`, `c = -3`, the integrand is `-1/3` at `x = 0`,
where the result contains the reciprocal of `x`. -/
theorem rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_complex :
    ¬rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsForAllExponents .complex := by
  intro h
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have pd := complexWithHeads_powDefined_third_iff .none
  let env : String → ℂ := fun s => if s = "c" then -3 else 1
  have hK : rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, cubeRootQuadraticConditions, cubeRootQuadraticIntegrand, cubeRootQuadraticArctanhForm, env]
  suffices H : (∀ c ∈ rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none) env c) ∧
      (∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none) (Function.update env "x" v) rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.body) by
    have G := h.antiderivative_at rfl env hK H.1 0 H.2
    have bad := G.1.self_of_nhds
    change DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none)
      (Function.update env "x" 0) rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.result at bad
    dsimp only [rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, cubeRootQuadraticIntegrand, cubeRootQuadraticArctanhForm] at bad
    read_rule at bad
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, not_true_eq_false, or_self, and_false, false_and] at bad
  constructor
  · norm_num [rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, env, cubeRootQuadraticConditions, cubeRootQuadraticIntegrand, List.dropLast, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, env, cubeRootQuadraticIntegrand, cubeRootQuadraticArctanhForm]
    read_rule
    simp only [pr, pn, toInt, pd, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
      exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_three_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_mem_slitPlane_and_ne_zero (1) (show (-3 : ℂ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    rw [one_mul] at h1; exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩

end OSR.Rubi
