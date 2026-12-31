module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.Lemmas.ReciprocalSquare
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.LocalFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section
noncomputable section

/-! # The varying cut in the reciprocal-square substitution

Write `Q = a + b*x^2`. The source already needs `Q` to lie off the principal cut.
Under the substitution `y = x / sqrt Q`, the base in the residual is
`1 - b*y^2 = a/Q`. Thus, wherever the source is regular, the literal residual
requires `a/Q` to lie off the principal cut as well. This is equivalent to
requiring `1 + b*x^2/a` off the cut, since the slit plane is invariant under
reciprocal. The two fractional powers in the prefactor use these same bases.

The product of the principal powers of `Q` and `a/Q` is locally constant, not
necessarily the principal power of `a`. This distinction removes the parameter
condition asking for a defined principal logarithm of `a`. The two cuts are
tested at the actual bases, not at their product. The varying cut cannot be
removed from this formula: at `a = -1`, `b = 1`, `x = 2`, the source base is
`3` and the residual base is `-1/3`.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Preserve the written residual and prefactor; exclude only the additional
varying slit-plane obstruction. -/
def rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionOffResidualCut : CalculusRule := { rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution with
  id := rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.id ++ "OffResidualCut"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA] }

def rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionOffResidualCut.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionOffResidualCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionOffResidualCut.heads rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionOffResidualCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionOffResidualCut.heads], fun E _ => ?_⟩
  have ha' : Condition.ne (.var "a") (.int 0) ∈ rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionOffResidualCut.conditions := by
    simp [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionOffResidualCut, rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution]
  have hb' : Condition.ne (.var "b") (.int 0) ∈ rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionOffResidualCut.conditions := by
    simp [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionOffResidualCut, rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution]
  refine ⟨show BranchCutsAreThin _ _ "x" rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionOffResidualCut.conditions rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.body [Section01_01_02_01.onePlusBTimesXSquaredOverA] from
    branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e he => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    have a0 := ne_zero_of_conditionHoldsWithPowers hc "a" ha'
    have b0 := ne_zero_of_conditionHoldsWithPowers hc "b" hb'
    refine ⟨.of_forall fun v => ?_, (hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv a0 b0).congr fun v => ?_⟩
    · slope_values [Section01_01_02_01.onePlusBTimesXSquaredOverA]
      simp only [Section01_01_02_01.complex_power_defined_two, Section01_01_02_01.complex_power_defined_neg_one_iff]
      exact ⟨trivial, a0⟩
    · slope_values [Section01_01_02_01.onePlusBTimesXSquaredOverA]
      simp only [Section01_01_02_01.complexWithHeads_pow_two, Section01_01_02_01.complexWithHeads_pow_neg_one]
  change SubstitutionHoldsForAllExponents _ _ "x" rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionOffResidualCut.conditions
    (undefinedOnBranchCutsOf rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.body [Section01_01_02_01.onePlusBTimesXSquaredOverA]) rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.result rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.integrals rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.substs
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc =>
    ⟨fun v => 1 * ((env "a" + env "b" * v ^ 2) ^ (2 * 3⁻¹ : ℂ) *
      (env "a" * (env "a" + env "b" * v ^ 2)⁻¹) ^ (2 * 3⁻¹ : ℂ))⁻¹,
    fun v => v * (ComplexFunctions.sqrt (env "a" + env "b" * v ^ 2))⁻¹, fun t hF => ?_⟩
  have a0 := ne_zero_of_conditionHoldsWithPowers hc "a" ha'
  have b0 := ne_zero_of_conditionHoldsWithPowers hc "b" hb'
  have hs : ∀ᶠ v in 𝓝 t, env "a" + env "b" * v ^ 2 ∈ Complex.slitPlane ∧
      env "a" * (env "a" + env "b" * v ^ 2)⁻¹ ∈ Complex.slitPlane := hF.mono fun v hv => by
    obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
    have h2 := (h2 _ (List.mem_singleton.2 rfl)).2
    slope_values [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution] at h1
    slope_values [Section01_01_02_01.onePlusBTimesXSquaredOverA] at h2
    simp only [Section01_01_02_01.complex_power_defined_two, Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complex_neg_one_is_int_or_power_defined, Section01_01_02_01.complexWithHeads_pow_two, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complex_power_defined_nonint_iff_mem_slitPlane _ Section01_01_02_01.complex_seven_sixths_ne_intCast] at h1 h2
    refine ⟨h1.1.2.2, ?_⟩
    rw [show env "a" * (env "a" + env "b" * v ^ 2)⁻¹ = (1 + env "b" * v ^ 2 * (env "a")⁻¹)⁻¹ by
      rw [show 1 + env "b" * v ^ 2 * (env "a")⁻¹ = (env "a" + env "b" * v ^ 2) * (env "a")⁻¹ by
        field_simp, mul_inv, inv_inv, mul_comm]]
    exact Section01_01_02_01.inv_mem_slitPlane_of_mem h2
  constructor
  · filter_upwards [Section01_01_02_01.eventually_cpow_mul_div_cpow_eq (q := fun v => env "a" + env "b" * v ^ 2) (2 * 3⁻¹)
      (by fun_prop) hs] with v hv
    rw [hv]
  filter_upwards [hs] with v ⟨hq, hw⟩
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  generalize hqv : env "a" + env "b" * v ^ 2 = q at *
  have q0 := Complex.slitPlane_ne_zero hq
  have w0 := Complex.slitPlane_ne_zero hw
  have S2 : ComplexFunctions.sqrt q ^ 2 = q := by simp [ComplexFunctions.sqrt]
  have S0 : ComplexFunctions.sqrt q ≠ 0 := fun h0 => q0 (by rw [← S2, h0]; norm_num)
  have ey : 1 + -1 * env "b" * (v * (ComplexFunctions.sqrt q)⁻¹) ^ 2 = env "a" * q⁻¹ := by
    rw [mul_pow, inv_pow, S2, ← hqv]; rw [← hqv] at q0; field_simp; ring
  have hd := Section01_01_02_01.hasStrictDerivAt_div_sqrt_quadratic_complex (a := env "a") (b := env "b") (v := v)
    (by rwa [hqv])
  rw [hqv] at hd
  slope_values [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution]
  simp only [Section01_01_02_01.complex_power_defined_two, Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complex_neg_one_is_int_or_power_defined, Section01_01_02_01.complexWithHeads_pow_two, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complex_power_defined_nonint_iff_mem_slitPlane _ Section01_01_02_01.two_thirds_complex_ne_int,
    Section01_01_02_01.complex_power_defined_nonint_iff_mem_slitPlane _ Section01_01_02_01.one_third_complex_ne_int, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, hqv, ey]
  obtain ⟨Q, W, Q0, W0, e1, e2, e3, e4, e5, e6⟩ := Section01_01_02_01.powers_eq_powers_of_sixth_and_cube_roots_complex q0 w0
  have p : ∀ z m : ℂ, (PowerExtension.complexWithHeads E).pow z m = z ^ m := fun _ _ => rfl
  simp only [p, e2, e3, e5, e6]
  refine ⟨⟨⟨⟨trivial, .inl hq⟩, S0⟩, trivial⟩, fun E' hE hx => ?_, ⟨⟨trivial, trivial, hw⟩, W0⟩, _, hd,
    mul_ne_zero w0 (inv_ne_zero S0), ?_⟩
  · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hqv, e3, e5]
    simp [hq, q0, hw, Q0, W0]
  · rw [e4, e1]
    field_simp

end OSR.Rubi
