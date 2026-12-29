module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_03.StatedRules001To006
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Real transfers out of tangent and cotangent

A nonintegral power of the reciprocal denominator in the source forces it
to be positive, so the linear factor can be cleared at any real order.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem clear_real_trig_denominator {v w a b m n r : ℝ}
    (hv : RealPowerIsDefined v m) (h : RealPowerIsDefined (a + b * (w * v⁻¹)) n)
    (hc : (∃ k : ℤ, n = k) ∨ ¬ ∃ k : ℤ, m = k) :
    RealPowerIsDefined v (m + -1 * n) ∧ RealPowerIsDefined (a * v + b * w) n ∧
      v ^ (m + -1 * n) * w ^ r * (a * v + b * w) ^ n =
        v ^ m * w ^ r * (a + b * (w * v⁻¹)) ^ n := by
  have hsplit : (∃ k : ℤ, n = k) ∨ 0 < v := hc.imp id hv.pos
  have hd : RealPowerIsDefined v (m + -1 * n) := hsplit.elim
    (fun ⟨k, hk⟩ => hk ▸ hv.sub_int k) .inl
  have hn : RealPowerIsDefined v n := hsplit.elim
    (fun ⟨k, hk⟩ => hk ▸ .of_int_exponent hv.ne_zero k) .inl
  have hlin : a * v + b * w = v * (a + b * (w * v⁻¹)) := by field_simp [hv.ne_zero]
  have hlinpow : RealPowerIsDefined (a * v + b * w) n ∧
      (a * v + b * w) ^ n = v ^ n * (a + b * (w * v⁻¹)) ^ n := by
    rw [hlin]
    rcases hsplit with ⟨k, rfl⟩ | hp
    · exact ⟨.of_int_exponent (mul_ne_zero hv.ne_zero h.ne_zero) k, by
        simp only [Real.rpow_intCast, mul_zpow]⟩
    · by_cases hi : ∃ k : ℤ, n = k
      · obtain ⟨k, rfl⟩ := hi
        exact ⟨.of_int_exponent (mul_ne_zero hv.ne_zero h.ne_zero) k, by
          simp only [Real.rpow_intCast, mul_zpow]⟩
      · exact ⟨.inl (mul_pos hp (h.pos hi)), Real.mul_rpow hp.le (h.pos hi).le⟩
  have he := hd.add hn
  rw [show m + -1 * n + n = m by ring] at he
  refine ⟨hd, hlinpow.1, ?_⟩
  rw [hlinpow.2, he]
  ring

private theorem half_not_integer : ¬ ∃ k : ℤ, (1 : ℝ) / 2 = k := by
  rintro ⟨k, hk⟩
  have hl : 0 < (k : ℝ) := by rw [← hk]; norm_num
  have hu : (k : ℝ) < 1 := by rw [← hk]; norm_num
  have hl' : 0 < k := by exact_mod_cast hl
  have hu' : k < 1 := by exact_mod_cast hu
  omega

/-- Clear the written cos denominator if the source power fixes its sign. -/
def rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewritingWithSignDeterminingWeight : CalculusRule :=
  { rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting with
    id := "integration.rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewritingWithSignDeterminingWeight"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m:5"
    conditions := [.or (.int (.var "n")) (.nint (.var "m"))] }

def rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewritingWithSignDeterminingWeight.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewritingWithSignDeterminingWeight_holds_real :
    rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewritingWithSignDeterminingWeight.HoldsForAllExponentsWithHeads rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewritingWithSignDeterminingWeight.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewritingWithSignDeterminingWeight.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewritingWithSignDeterminingWeight, rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
  read_rule
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.tan_eq_sin_div_cos, div_eq_mul_inv] at hc hF ⊢
  obtain ⟨hd, hb, he⟩ := clear_real_trig_denominator (r := env "p") hF.1.1 hF.2.2 hc
  exact ⟨⟨⟨.inr hd, hF.1.2⟩, hb⟩, he⟩

set_option linter.unusedSimpArgs false in
theorem rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewritingWithSignDeterminingWeight_instance_real :
    let r := rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewritingWithSignDeterminingWeight
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "x" then 0 else
      if s = "m" ∨ s = "n" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  norm_num [rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewritingWithSignDeterminingWeight, rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    half_not_integer, hcos, hsin, hcos.ne', hsin.ne', Real.tan_pi_div_four, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Clear the written sin denominator if the source power fixes its sign. -/
def rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewritingWithSignDeterminingWeight : CalculusRule :=
  { rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting with
    id := "integration.rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewritingWithSignDeterminingWeight"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m:6"
    conditions := [.or (.int (.var "n")) (.nint (.var "m"))] }

def rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewritingWithSignDeterminingWeight.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewritingWithSignDeterminingWeight_holds_real :
    rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewritingWithSignDeterminingWeight.HoldsForAllExponentsWithHeads rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewritingWithSignDeterminingWeight.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewritingWithSignDeterminingWeight.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewritingWithSignDeterminingWeight, rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
  read_rule
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.cot_eq_cos_div_sin, div_eq_mul_inv] at hc hF ⊢
  obtain ⟨hd, hb, he⟩ := clear_real_trig_denominator (r := env "p") hF.1.1 hF.2.2 hc
  exact ⟨⟨⟨.inr hd, hF.1.2⟩, hb⟩, he⟩

set_option linter.unusedSimpArgs false in
theorem rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewritingWithSignDeterminingWeight_instance_real :
    let r := rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewritingWithSignDeterminingWeight
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "x" then 0 else
      if s = "m" ∨ s = "n" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  norm_num [rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewritingWithSignDeterminingWeight, rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    half_not_integer, hcos, hsin, hcos.ne', hsin.ne', Real.tan_pi_div_four, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]

end OSR.Rubi
