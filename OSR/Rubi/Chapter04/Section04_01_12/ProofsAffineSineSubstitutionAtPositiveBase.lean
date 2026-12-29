module

public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules003To022
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.PositivePointsOfFunctions
import OSR.Toolkit.PowerOfPower
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # The affine sine substitution at any order on the positive base chart

The sine profile repeats, so an affine phase with nonzero slope always
reaches a positive-base neighborhood of the source if the source exists.
On that neighborhood, no integrality test on `1/n` is needed.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the written divisor and work on `e + f*x > 0`, where real powers compose. -/
def rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase : CalculusRule :=
  { rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate with
    id := "integration.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:11"
    offCutReal := [.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))]
    conditions := [.ne (.app2 .mul (.var "n") (.var "f")) (.int 0)] }

def rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.heads : List HeadSemantics := []


private theorem affine_sine_positive_base_exists (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.conditions rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.body rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.offCutReal := by
  intro env hc ⟨t, ht⟩
  have h := ht.self_of_nhds
  simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase, rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    pow_defined_iff_real, realWithHeads_pow, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hc h
  have hf := hc.2
  obtain ⟨s, hs⟩ := exists_pos_near_of_periodic continuousWhereDefined_sin (fun _ _ _ => trivial)
    Real.sin_add_int_mul_two_pi (t := env "e" + env "f" * t) ⟨trivial, h.2⟩
  let x₀ := (s - env "e") / env "f"
  have he : env "e" + env "f" * x₀ = s := by dsimp [x₀]; field_simp; ring
  have hcont : ContinuousAt (fun x : ℝ => env "e" + env "f" * x) x₀ := by fun_prop
  -- Pull a positive-base neighborhood back through the original affine map.
  rw [← he] at hs
  refine ⟨x₀, (hcont.eventually hs).mono fun _ hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
  · simpa [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase, rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, DefinedWithPowers, evalWithPowers, pow_defined_iff_real, realWithHeads_pow,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, RealPowerIsDefined] using And.intro (Or.inl hv.1) hv.2.2
  · intro e hm
    have eq := List.mem_singleton.1 hm
    subst e
    exact ⟨by simp [DefinedWithPowers], by simpa [evalWithPowers] using hv.1⟩

private theorem affine_sine_substitution_at_positive_base (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.conditions (undefinedOnBranchCutsOf rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.body rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.offCutReal) rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.result rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.integrals rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.substs := by
  intro env hc t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have h := hF.mono fun _ h => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
  have hF := h.mono fun _ h => h.1
  have hpos := h.mono fun _ h => (h.2 _ (List.mem_singleton_self _)).2
  simp only [evalWithPowers_undefinedOnBranchCutsOf]
  simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase, rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hc hF hpos ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn := hc.1
  have hf := hc.2
  have hp := hpos.self_of_nhds
  have hrt := isPowerOfPowerAt_real (E := E) (k := n) (s := n⁻¹ + -1) hp
  have hu1 := K.defined_nhds _ _ hrt.defined
  have hsin : ContinuousAt (fun x : ℝ => a + b * Real.sin (c + d * x)) ((e + f * t) ^ n) := by fun_prop
  have hu2 := hsin.eventually (K.defined_nhds _ _ hb2.self_of_nhds)
  refine ⟨⟨hb1, ⟨.inl hn, hu1⟩, hu2⟩, fun Φ h1 => ⟨.inl ⟨hn, hf⟩, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun x => (PowerExtension.realWithHeads E).pow (e + f * x) n) h1
    (K.hasDerivAt_comp_div hb1.self_of_nhds (((hasDerivAt_id' t).const_mul f).const_add e))).const_mul _).congr_deriv ?_
  rw [hrt.eq]
  simp only [realWithHeads_pow, mul_one]
  rw [show n * (n⁻¹ + -1) = 1 - n by field_simp; ring, Real.rpow_sub hp, Real.rpow_one]
  have hpow : (e + f * t) ^ n ≠ 0 := (Real.rpow_pos_of_pos hp n).ne'
  field_simp [hp.ne', hpow]

theorem rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase_holds_real :
    rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.HoldsForAllExponentsWithHeads rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.heads])
    affine_sine_positive_base_exists affine_sine_substitution_at_positive_base

/-- An order whose reciprocal is not integral on the positive chart. -/
theorem rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase_instance_real :
    let env : String → ℝ := fun s => if s = "n" then 2/3 else if s = "b" ∨ s = "x" then 0 else 1
    (∀ c ∈ rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.body ∧
      ∀ e ∈ rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase.offCutReal, 0 < evalWithPowers FieldInterpretation.real PowerExtension.real env e := by
  norm_num [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionAtPositiveBase, rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real]

end OSR.Rubi
