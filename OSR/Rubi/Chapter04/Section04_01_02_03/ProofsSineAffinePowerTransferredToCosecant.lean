module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules001To036
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Transferring a real affine sine power to cosecant

The existing weighted cosecant power fixes its own base positive when its
order is nonintegral. The scale power in the result fixes the sign of the
scale at nonintegral affine order, leaving no further sign assumptions.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem transfer_sine_power {s g a b p m : ℝ} (hs : s ≠ 0)
    (hw : RealPowerIsDefined (g * s⁻¹) p) (h : RealPowerIsDefined (a + b * s) m)
    (hg : RealPowerIsDefined g m) (hc : (∃ k : ℤ, m = k) ∨ ¬ ∃ k : ℤ, p = k) :
    RealPowerIsDefined (g * s⁻¹) (p + -1 * m) ∧ RealPowerIsDefined (b + a * s⁻¹) m ∧
      g ^ m * ((g * s⁻¹) ^ (p + -1 * m) * (b + a * s⁻¹) ^ m) =
        (g * s⁻¹) ^ p * (a + b * s) ^ m := by
  let u := g * s⁻¹
  have key : a + b * s = s * (b + a * s⁻¹) := by field_simp [hs]; ring
  have hc' : (∃ k : ℤ, m = k) ∨ (0 < g ∧ 0 < u ∧ 0 < s) := by
    apply or_iff_not_imp_left.2
    intro hm
    have hp := hw.pos (hc.resolve_left hm)
    have hgp := hg.pos hm
    exact ⟨hgp, hp, inv_pos.1 (pos_of_mul_pos_right hp hgp.le)⟩
  have hsdef : RealPowerIsDefined (s * (b + a * s⁻¹)) m := key ▸ h
  obtain ⟨hd, he⟩ := hsdef.const_mul (hc'.imp id fun h => h.2.2)
  have hu : RealPowerIsDefined u m := hc'.elim
    (fun ⟨j, hj⟩ => hj ▸ .of_int_exponent hw.ne_zero j) (fun h => .inl h.2.1)
  have hv : RealPowerIsDefined u (p + -1 * m) := hc'.elim
    (fun ⟨j, hj⟩ => hj ▸ hw.sub_int j) (fun h => .inl h.2.1)
  have hgu : g ^ m = u ^ m * s ^ m := by
    have eq : g = u * s := by dsimp [u]; rw [mul_assoc, inv_mul_cancel₀ hs, mul_one]
    conv_lhs => rw [eq]
    rcases hc' with ⟨j, rfl⟩ | hp
    · simp only [Real.rpow_intCast, mul_zpow]
    · exact Real.mul_rpow hp.2.1.le hp.2.2.le
  have hadd := hv.add hu
  rw [show p + -1 * m + m = p by ring] at hadd
  have he' : (a + b * s) ^ m = s ^ m * (b + a * s⁻¹) ^ m := by simpa only [← key] using he
  refine ⟨hv, hd, ?_⟩
  change g ^ m * (u ^ (p + -1 * m) * _) = u ^ p * _
  rw [hgu, he', hadd]
  ring

/-- Keep the scale power and the sign test on the existing cosecant weight. -/
def rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithDefinedScale : CalculusRule :=
  { rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting with
    id := "integration.rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithDefinedScale"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:35"
    conditions := [.or (.int (.var "m")) (.nint (.var "p")), .defined (.pow (.var "g") (.var "m"))] }

def rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithDefinedScale.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithDefinedScale_holds_real :
    rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithDefinedScale.HoldsForAllExponentsWithHeads
      rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithDefinedScale.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithDefinedScale.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithDefinedScale,
    rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
  read_rule
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    RealFunctions.csc, one_div, Int.cast_neg, Int.cast_one] at hc hF ⊢
  obtain ⟨⟨hs, hp⟩, hm⟩ := hF.1
  obtain ⟨hd, hb, he⟩ := transfer_sine_power hs hp hm hc.2 hc.1
  refine ⟨⟨⟨⟨hs, .inr hd⟩, ⟨hs, hb⟩⟩, hF.2⟩, hc.2, ?_⟩
  rw [← mul_assoc, he]

private theorem half_not_integer : ¬ ∃ k : ℤ, (1 : ℝ) / 2 = k := by
  rintro ⟨k, hk⟩
  have hl : 0 < (k : ℝ) := by rw [← hk]; norm_num
  have hu : (k : ℝ) < 1 := by rw [← hk]; norm_num
  have hl' : 0 < k := by exact_mod_cast hl
  have hu' : k < 1 := by exact_mod_cast hu
  omega

set_option linter.unusedSimpArgs false in
theorem rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithDefinedScale_instance_real :
    let r := rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithDefinedScale
    let env : String → ℝ := fun s => if s = "x" then 0 else if s = "e" then Real.pi / 6 else
      if s = "m" ∨ s = "p" then 1/2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithDefinedScale,
    rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Real.sin_pi_div_six, RealFunctions.csc, half_not_integer]

end OSR.Rubi
