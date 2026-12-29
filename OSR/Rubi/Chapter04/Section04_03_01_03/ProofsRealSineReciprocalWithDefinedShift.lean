module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_03.StatedRule004
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # The real cosecant reciprocal prefactor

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
def rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithDefinedShift : CalculusRule :=
  { rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting with
    id := "integration.rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithDefinedShift"
    legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n:4"
    conditions := [.or (.int (.fn "k" (.args [(.var "m")]))) (.nint (.var "m")),
    .defined (.fn "k" (.args [(.var "m")]))] }

def rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithDefinedShift.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithDefinedShift_holds_real :
    rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithDefinedShift.HoldsForAllExponentsWithHeads
      rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithDefinedShift.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithDefinedShift.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc t _ => ?_
  simp only [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithDefinedShift] at hc
  read_rule at hc
  refine ⟨1, .of_forall fun x hF => ?_⟩
  simp only [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithDefinedShift,
    rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting] at hF ⊢

  read_rule at hF ⊢
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_neg_one, Int.cast_neg, Int.cast_one, RealFunctions.csc, one_div] at hc hF ⊢
  let z := env "e" + env "f" * x
  let u := env "d" * (Real.sin z)⁻¹
  let j := E.fn "k" [env "m"]
  have h : RealPowerIsDefined u (env "m") := hF.1.2
  have hd : env "d" ≠ 0 := left_ne_zero_of_mul h.ne_zero
  have he : RealPowerIsDefined u (env "m" + -1 * j) := by
    rcases hc.1 with ⟨_, k, hk⟩ | hnon
    · change j = (k : ℝ) at hk
      rw [hk]
      exact h.sub_int k
    · exact .inl (h.pos hnon)
  have er : Real.sin z * (env "d")⁻¹ = u⁻¹ := by rw [show u = env "d" * (Real.sin z)⁻¹ from rfl, mul_inv_rev, inv_inv]
  -- The same inverse-power law supplies definedness and the value on either real sign.
  let L := InterpretationLaws.realWithHeads E
  let J := PowerIdentities.realWithHeads E
  obtain ⟨dE, eE⟩ := J.inv u _ (L.pow_neg_defined he)
  simp only [neg_neg, realWithHeads_pow] at dE eE
  have he' : RealPowerIsDefined u⁻¹ (env "m" + -1 * j) := dE
  have heval : (u⁻¹) ^ (env "m" + -1 * j) = (u ^ (env "m" + -1 * j))⁻¹ :=
    eE.trans (L.pow_neg he)
  obtain ⟨dM, eM⟩ := J.inv u _ (L.pow_neg_defined h)
  simp only [neg_neg, realWithHeads_pow] at dM eM
  have hm' : RealPowerIsDefined u⁻¹ (env "m") := dM
  have hmval : (u⁻¹) ^ (env "m") = (u ^ (env "m"))⁻¹ := eM.trans (L.pow_neg h)
  change _ ∧ _ ∧ _ ∧ _
  rw [er]
  refine ⟨⟨hF.2, ⟨hd, hm'⟩, hm'.pow_ne⟩, ⟨⟨hF.1.1, hc.2, .inr he⟩, hd, hc.2, .inr he'⟩, ?_, ?_⟩
  · rw [heval, mul_inv_cancel₀ he.pow_ne]
  · rw [hmval, inv_inv, one_mul, mul_comm]

private theorem half_not_integer : ¬ ∃ k : ℤ, (1 : ℝ) / 2 = k := by
  rintro ⟨k, hk⟩
  have hl : 0 < (k : ℝ) := by rw [← hk]; norm_num
  have hu : (k : ℝ) < 1 := by rw [← hk]; norm_num
  have hl' : 0 < k := by exact_mod_cast hl
  have hu' : k < 1 := by exact_mod_cast hu
  omega

set_option linter.unusedSimpArgs false in
theorem rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithDefinedShift_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1/2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "x" then 0 else if s = "m" then 1/2 else 1
    let r := rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithDefinedShift
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hcsc : 0 < (Real.sin (Real.pi / 4))⁻¹ := inv_pos.2 hsin
  norm_num [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithDefinedShift,
    rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    pow_defined_iff_real, RealPowerIsDefined, RealFunctions.csc, one_div, Real.tan_pi_div_four, intValue?_eq_some_iff,
    hcos.ne', hsin.ne', hcsc, half_not_integer, evalArgumentsWithPowers, DefinedArgumentsWithPowers]

end OSR.Rubi
