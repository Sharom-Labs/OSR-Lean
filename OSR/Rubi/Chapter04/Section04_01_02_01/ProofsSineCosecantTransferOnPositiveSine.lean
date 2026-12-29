module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # A real sine–cosecant transfer at any order

The first affine source factor can rule out the entire negative half of the
sine range. There is no need for positivity of either affine base beyond the
ordinary source-domain test.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The affine factor is nonpositive all along the negative sine half-range
    if it is nonpositive at both endpoints. -/
private theorem nonpos_affine_on_neg_unit {a b v : ℝ} (ha : a ≤ 0) (hab : a ≤ b)
    (hv₁ : -1 ≤ v) (hv₂ : v ≤ 0) : a + b * v ≤ 0 := by
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 + v by linarith) ha
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hv₂) (sub_nonpos.mpr hab)
  linarith only [h₁, h₂, show (1 + v) * a + (-v) * (a - b) = a + b * v by ring]

private theorem csc_affine_quotient_real {v c d n : ℝ}
    (hv : v ≠ 0) (h : RealPowerIsDefined (c + d * v⁻¹) n)
    (hr : (∃ k : ℤ, n = k) ∨ 0 < v) :
    RealPowerIsDefined v n ∧ RealPowerIsDefined (d + c * v) n ∧
      (d + c * v) ^ n * (v ^ n)⁻¹ = (c + d * v⁻¹) ^ n := by
  have he : c + d * v⁻¹ = v⁻¹ * (d + c * v) := by field_simp [hv]; ring
  obtain ⟨hd, hh⟩ := (he ▸ h).const_mul (hr.imp id (inv_pos.2))
  have defv : RealPowerIsDefined v n := hr.elim
    (fun ⟨j, hj⟩ => hj ▸ .of_int_exponent hv j) .inl
  have hinv : v⁻¹ ^ n = (v ^ n)⁻¹ := by
    rcases hr with ⟨j, rfl⟩ | hp
    · simp only [Real.rpow_intCast, inv_zpow]
    · exact Real.inv_rpow hp.le _
  rw [hinv, ← he] at hh
  exact ⟨defv, hd, by rw [mul_comm, ← hh]⟩

/-- At nonintegral order, the first weight rules out nonpositive sine. -/
def rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithSignDeterminingWeight : CalculusRule :=
  { rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting with
    id := "integration.rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithSignDeterminingWeight"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:100"
    conditions := [.or (.int (.var "n")) (.nint (.var "m")), .or (.int (.var "n")) (.ge (.int 0) (.var "a")),
      .or (.int (.var "n")) (.ge (.var "b") (.var "a"))] }

def rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithSignDeterminingWeight.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithSignDeterminingWeight_holds_real :
    rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithSignDeterminingWeight.HoldsForAllExponentsWithHeads
      rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithSignDeterminingWeight.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithSignDeterminingWeight.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithSignDeterminingWeight,
    rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true]
  read_rule
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    RealFunctions.csc, one_div, Real.rpow_neg_one, Int.cast_neg, Int.cast_one] at hc hF ⊢
  let t := env "e" + env "f" * x
  have hsign : (∃ k : ℤ, env "n" = k) ∨ 0 < Real.sin t := by
    apply or_iff_not_imp_left.2
    intro hi
    by_contra hv
    have hpos := hF.1.pos (hc.1.resolve_left hi)
    have ha : env "a" ≤ 0 := (hc.2.1.resolve_left hi).elim le_of_lt (fun h => h.ge)
    have hb : env "a" ≤ env "b" := (hc.2.2.resolve_left hi).elim le_of_lt (fun h => h.ge)
    exact (not_lt_of_ge (nonpos_affine_on_neg_unit ha hb (Real.neg_one_le_sin t) (le_of_not_gt hv))) hpos
  obtain ⟨hd, hv, he⟩ := csc_affine_quotient_real hF.2.1 hF.2.2 hsign
  exact ⟨⟨⟨hF.1, hv⟩, hd, hd.pow_ne⟩, by rw [mul_assoc, he]⟩

private theorem half_not_integer : ¬ ∃ k : ℤ, (1 : ℝ) / 2 = k := by
  rintro ⟨k, hk⟩
  have hl : 0 < (k : ℝ) := by rw [← hk]; norm_num
  have hu : (k : ℝ) < 1 := by rw [← hk]; norm_num
  have hl' : 0 < k := by exact_mod_cast hl
  have hu' : k < 1 := by exact_mod_cast hu
  omega

set_option linter.unusedSimpArgs false in
theorem rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithSignDeterminingWeight_instance_real :
    let r := rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithSignDeterminingWeight
    let env : String → ℝ := fun s => if s = "a" ∨ s = "x" then 0 else if s = "e" then Real.pi / 6 else
      if s = "m" ∨ s = "n" then 1/2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithSignDeterminingWeight,
    rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, intValue?_eq_some_iff, Real.sin_pi_div_six, RealFunctions.csc, half_not_integer]

end OSR.Rubi
