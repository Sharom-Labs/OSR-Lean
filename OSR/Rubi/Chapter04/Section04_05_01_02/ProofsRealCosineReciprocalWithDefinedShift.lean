module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules005To086
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # The real cosine reciprocal prefactor

Where the source power is real, its reciprocal contributes its inverse.
The two written prefactor powers cancel whenever the shifted order is
admitted at that same base. A nonintegral source order already forces the
base to be positive and thus admits any defined shift.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The real source domain is unchanged. At a negative reciprocal base, the
   source order is integral, so the shifted powers have a value exactly when
   the shift is integral. At a positive base every defined shift works. -/
def rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithDefinedShift : CalculusRule :=
  { rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewriting with
    id := "integration.rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithDefinedShift"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:85"
    conditions := [.or (.int (.fn "k" (.args [(.var "m")]))) (.nint (.var "m")),
    .defined (.fn "k" (.args [(.var "m")]))] }

def rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithDefinedShift.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithDefinedShift_holds_real :
    rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithDefinedShift.HoldsForAllExponentsWithHeads
      rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithDefinedShift.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithDefinedShift.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc t _ => ?_
  simp only [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithDefinedShift] at hc
  read_rule at hc
  refine ⟨1, .of_forall fun x hF => ?_⟩
  simp only [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithDefinedShift,
    rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewriting] at hF ⊢

  read_rule at hF ⊢
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_neg_one, Int.cast_neg, Int.cast_one, RealFunctions.sec, one_div] at hc hF ⊢
  let z := env "e" + env "f" * x
  let u := env "d" * Real.cos z
  let j := E.fn "k" [env "m"]
  have h : RealPowerIsDefined u (env "m") := hF.1
  have hd : env "d" ≠ 0 := left_ne_zero_of_mul h.ne_zero
  have he : RealPowerIsDefined u (env "m" + -1 * j) := by
    rcases hc.1 with ⟨_, k, hk⟩ | hnon
    · change j = (k : ℝ) at hk
      rw [hk]
      exact h.sub_int k
    · exact .inl (h.pos hnon)
  have er : (Real.cos z)⁻¹ * (env "d")⁻¹ = u⁻¹ := by rw [show u = env "d" * Real.cos z from rfl, mul_inv_rev]
  -- The same inverse-power law supplies definedness and the value on either real sign.
  let L := InterpretationLaws.realWithHeads E
  let J := PowerIdentities.realWithHeads E
  obtain ⟨dE, eE⟩ := J.inv u _ (L.pow_neg_defined he)
  simp only [neg_neg, realWithHeads_pow] at dE eE
  have he' : RealPowerIsDefined u⁻¹ (env "m" + -1 * j) := dE
  have heval : (u⁻¹) ^ (env "m" + -1 * j) = (u ^ (env "m" + -1 * j))⁻¹ :=
    eE.trans (L.pow_neg he)
  obtain ⟨dM, eM⟩ := J.inv u _ h
  have hm' : RealPowerIsDefined u⁻¹ (-1 * env "m") := by simpa only [neg_one_mul, pow_defined_iff_real] using dM
  have hv : (u⁻¹) ^ (-1 * env "m") = u ^ (env "m") := by simpa only [neg_one_mul, realWithHeads_pow] using eM
  change _ ∧ _ ∧ _ ∧ _
  rw [er]
  refine ⟨⟨⟨⟨hF.2.1, hd⟩, .inr hm'⟩, hF.2⟩, ⟨⟨hc.2, .inr he⟩, ⟨hF.2.1, hd⟩, hc.2, .inr he'⟩, ?_, ?_⟩
  · rw [heval, mul_inv_cancel₀ he.pow_ne]
  · rw [hv, one_mul]

private theorem half_not_integer : ¬ ∃ k : ℤ, (1 : ℝ) / 2 = k := by
  rintro ⟨k, hk⟩
  have hl : 0 < (k : ℝ) := by rw [← hk]; norm_num
  have hu : (k : ℝ) < 1 := by rw [← hk]; norm_num
  have hl' : 0 < k := by exact_mod_cast hl
  have hu' : k < 1 := by exact_mod_cast hu
  omega

set_option linter.unusedSimpArgs false in
theorem rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithDefinedShift_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1/2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "x" then 0 else if s = "m" then 1/2 else 1
    let r := rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithDefinedShift
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hsec : 0 < (Real.cos (Real.pi / 4))⁻¹ := inv_pos.2 hcos
  norm_num [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithDefinedShift,
    rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    pow_defined_iff_real, RealPowerIsDefined, RealFunctions.sec, one_div, Real.tan_pi_div_four, intValue?_eq_some_iff,
    hcos, hcos.ne', hsec, half_not_integer, evalArgumentsWithPowers, DefinedArgumentsWithPowers]
  exact .inl (by positivity)

end OSR.Rubi
