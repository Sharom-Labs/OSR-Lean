module

public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRules002To033
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_01.Lemmas.ReciprocalSquare
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Split the reciprocal without changing the powered base

The square-root coordinate moves some regular source points to the residual's
principal cut. Lower the order instead by multiplying the denominator by the
original quadratic and distributing that same quadratic in the numerator.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The full written source has no parameter selectors. -/
def rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionAsPrinted : CalculusRule :=
  { rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution with
    id := rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.id ++ "AsPrinted"
    conditions := [] }

/-- At `a=-1,b=1,x=2` the quadratic is `3` on a regular source neighborhood.
The substituted residual base is `-1/3`, on the principal power cut. -/

theorem rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionAsPrinted_not_holds_complex : ¬ rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionAsPrinted.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  change SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none) (PowerExtension.complexWithHeads HeadInterpretation.none) "x"
    rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionAsPrinted.conditions rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.body rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.result rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.integrals rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.substs at h
  let env : String → ℂ := fun s => if s = "a" then -1 else 1
  have ea : env "a" = -1 := rfl
  have eb : env "b" = 1 := rfl
  have hcs : ∀ c ∈ rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionAsPrinted.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none)
      (PowerExtension.complexWithHeads HeadInterpretation.none) env c := by
    simp [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionAsPrinted]
  have hF : ∀ᶠ v in 𝓝 (2 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none)
      (PowerExtension.complexWithHeads HeadInterpretation.none) (Function.update env "x" v) rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.body := by
    have : ∀ᶠ v : ℂ in 𝓝 2, -1 + 1 * v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => -1 + 1 * v ^ 2) 2 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
    refine this.mono fun v hv => ?_
    slope_values [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution]
    simp only [Section01_01_02_01.complex_power_defined_two, Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complex_neg_one_is_int_or_power_defined, Section01_01_02_01.complexWithHeads_pow_two, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complex_power_defined_nonint_iff_mem_slitPlane _ Section01_01_02_01.complex_seven_sixths_ne_intCast, ea, eb]
    exact ⟨⟨trivial, trivial, hv⟩, (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2
      (Complex.slitPlane_ne_zero hv)⟩
  have hG := ((h env hcs 2 hF).1 _ (List.mem_singleton.2 rfl)).2.self_of_nhds
  simp only [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution, substitutedValueAtWithPowers, List.lookup, beq_self_eq_true] at hG
  slope_values [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution] at hG
  simp only [Section01_01_02_01.complex_power_defined_two, Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complex_neg_one_is_int_or_power_defined, Section01_01_02_01.complexWithHeads_pow_two, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complex_power_defined_nonint_iff_mem_slitPlane _ Section01_01_02_01.one_third_complex_ne_int, ea, eb,
    Section01_01_02_01.complexWithHeads_root_two_eq_sqrt] at hG
  have h1 := hG.1.2.2
  rw [mul_pow, inv_pow, show ComplexFunctions.sqrt (-1 + 1 * 2 ^ 2) ^ 2 = -1 + 1 * 2 ^ 2 by simp [ComplexFunctions.sqrt]] at h1
  rw [show (1 : ℂ) + -1 * 1 * (2 ^ 2 * (-1 + 1 * 2 ^ 2)⁻¹) = ((-3⁻¹ : ℝ) : ℂ) by
    push_cast; norm_num, Complex.ofReal_mem_slitPlane] at h1
  norm_num at h1


namespace ReciprocalPowerSplitting

abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev inv (u : Expr) := u.pow (.int (-1))
abbrev xSquared := (v "x").pow (.int 2)
abbrev quadratic := add (v "a") (mul (v "b") xSquared)
abbrev powered := quadratic.pow (mul (.int 7) (inv (.int 6)))
abbrev lowered := inv (mul quadratic powered)

end ReciprocalPowerSplitting

open ReciprocalPowerSplitting

/-- The new denominators are nonzero wherever the original reciprocal is defined. -/
def rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionByReciprocalPowerSplitting : CalculusRule :=
  { rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionAsPrinted with
    id := rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.id ++ "ByReciprocalPowerSplitting"
    shape := .antiderivRec
    substs := []
    result := add (mul (v "a") (v "I1")) (mul (v "b") (v "I2"))
    integrals := [("I1", lowered), ("I2", mul xSquared lowered)] }

def rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionByReciprocalPowerSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionByReciprocalPowerSplitting_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionByReciprocalPowerSplitting.heads rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionByReciprocalPowerSplitting .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads (by decide)
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionByReciprocalPowerSplitting.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.two_integral_reduction_holds (by decide) fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionByReciprocalPowerSplitting, rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionAsPrinted, rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution, lowered, quadratic, powered, xSquared, v] at ht ⊢
  read_rule at ht ⊢
  generalize env "a" = a, env "b" = b at ht ⊢
  obtain ⟨hq, hR⟩ := ht
  have hq0 := L.pow.ne_zero _ _ (hq.resolve_left fun ⟨k, hk, _⟩ =>
    Section01_01_02_01.complex_seven_sixths_ne_intCast k hk)
  refine ⟨fun _ => 0, fun _ => a, fun _ => b, 0, fun _ _ _ => by simp,
    hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · exact ⟨hq, mul_ne_zero hq0 hR⟩
  · exact ⟨hq, mul_ne_zero hq0 hR⟩
  · rw [one_mul, zero_add, ← mul_assoc, ← add_mul]
    rw [mul_inv_rev, ← mul_assoc, mul_right_comm, mul_inv_cancel₀ hq0, one_mul]

/-- The reciprocal splitting preserves the entire written source, including zero coefficients. -/
theorem rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionAsPrinted [] [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionByReciprocalPowerSplitting] .complex := by
  let E : HeadInterpretation ℂ := .none
  let env : String → ℂ := fun _ => 1
  refine ⟨by simp, ?_, ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · simp [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionAsPrinted]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 0 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hQ] with v hv
    norm_num [CoverageReading.complex, rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionAsPrinted, rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution, env, E,
      Function.update, HasValueOffCuts, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, PowerExtension.complex,
      PrincipalDomain.complex, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, Complex.cpow_natCast, Complex.cpow_neg_one,
      Complex.cpow_ne_zero_iff_of_exponent_ne_zero, Complex.slitPlane_ne_zero hv, hv]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi
