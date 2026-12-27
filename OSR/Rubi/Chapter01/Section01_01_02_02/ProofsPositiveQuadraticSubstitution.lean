module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
import Mathlib.Data.String.Basic
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Normalizing a quadratic by `x / √(a + b x²)` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem positive_scale_power {x r m : ℝ} (hr : 0 < r) (hx : RealPowerIsDefined x m) :
    RealPowerIsDefined (x * r) m ∧ (x * r) ^ m = x ^ m * r ^ m := by
  obtain hp | ⟨hn, k, rfl⟩ := hx
  · exact ⟨Or.inl (mul_pos hp hr), Real.mul_rpow hp.le hr.le⟩
  · exact ⟨Or.inr ⟨mul_ne_zero hn hr.ne', k, rfl⟩, by simp only [Real.rpow_intCast, mul_zpow]⟩

private theorem normalized_quadratic {a b t : ℝ} (hq : 0 < a + b * t ^ 2) :
    1 + -b * (t * (√(a + b * t ^ 2))⁻¹) ^ 2 = a * (a + b * t ^ 2)⁻¹ := by
  rw [mul_pow, inv_pow, Real.sq_sqrt hq.le]
  field_simp
  ring

private theorem normalized_power_jacobian {a q t m p : ℝ} (ha : 0 < a) (hq : 0 < q)
    (ht : RealPowerIsDefined t m) :
    a ^ (p + (m + 1) * 2⁻¹) *
      ((t * (√q)⁻¹) ^ m * ((a * q⁻¹) ^ (p + (m + 1) * 2⁻¹ + 1))⁻¹ *
        (a * ((√q) ^ 3)⁻¹)) = t ^ m * q ^ p := by
  rw [(positive_scale_power (inv_pos.mpr (Real.sqrt_pos.2 hq)) ht).2]
  simp only [Real.sqrt_eq_rpow, Real.inv_rpow (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le,
    Real.mul_rpow ha.le (inv_nonneg.mpr hq.le), Real.inv_rpow hq.le, mul_inv_rev,
    ← Real.rpow_natCast_mul hq.le]
  let s := p + (m + 1) * (2 : ℝ)⁻¹
  have hA : a ^ s * a * (a ^ (s + 1))⁻¹ = 1 := by
    rw [Real.rpow_add ha s 1, Real.rpow_one, mul_inv_cancel₀ (by positivity)]
  have hQ : (q ^ ((1 / 2) * m))⁻¹ * q ^ (s + 1) * ((q ^ (1 / 2 : ℝ)) ^ 3)⁻¹ = q ^ p := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hq.le, ← Real.rpow_neg hq.le, ← Real.rpow_neg hq.le,
      ← Real.rpow_add hq, ← Real.rpow_add hq]
    congr 1
    dsimp [s]
    ring
  rw [inv_inv]
  calc
    _ = t ^ m * (a ^ s * a * (a ^ (s + 1))⁻¹) *
        ((q ^ ((1 / 2) * m))⁻¹ * q ^ (s + 1) * ((q ^ (1 / 2 : ℝ)) ^ 3)⁻¹) := by ring
    _ = _ := by rw [hA, hQ, mul_one]

/-- On the source domain the quadratic is positive, so no branch cut is needed. -/
def rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand : CalculusRule :=
  { rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution with
    id := "integration.rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand"
    conditions := [.gt (.var "a") (.int 0), .or (.ge (.var "b") (.int 0)) (.nint (.var "p"))]
    description := "Normalize the quadratic power on the positive-radicand chart" }

def rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand.heads : List HeadSemantics := []

theorem rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand_holds_real :
    rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand.heads], fun E _ => ?_⟩
  intro env hc t hF
  simp [rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand, rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    realWithHeads_pow, pow_defined_iff_real, Real.rpow_two, Real.rpow_one, Real.rpow_neg_one,
    intValue_real_two, intValue_real_neg_one, ← one_div, intValue_real_half_eq_none,
    RealPowerIsDefined, ← Real.sqrt_eq_rpow] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "p" = p at *
  let y := t * (√(a + b * t ^ 2))⁻¹
  have hq : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 :=
    hF.2.mono fun x h => by
      rcases hc.2 with hb | hp
      · exact add_pos_of_pos_of_nonneg hc.1 (mul_nonneg (hb.elim le_of_lt Eq.ge) (sq_nonneg x))
      · exact h.resolve_right fun hh => hh.2.elim fun k hk => hp k ((intValue?_eq_some_iff _ _).2 hk)
  have hqt := hq.self_of_nhds
  have hy := normalized_quadratic hqt
  have hp : 0 < 1 + -b * y ^ 2 := hy ▸ mul_pos hc.1 (inv_pos.mpr hqt)
  have hpn : ∀ᶠ x in 𝓝 y, 0 < 1 + -b * x ^ 2 :=
    (show ContinuousAt (fun x : ℝ => 1 + -b * x ^ 2) y by fun_prop).eventually (lt_mem_nhds hp)
  have hyt : RealPowerIsDefined y m := (positive_scale_power
    (inv_pos.mpr (Real.sqrt_pos.2 hqt)) hF.1.self_of_nhds).1
  have hyn : ∀ᶠ x in 𝓝 y, RealPowerIsDefined x m := by
    rcases hyt with h | ⟨h, k, hk⟩
    · exact (lt_mem_nhds h).mono fun _ hx => Or.inl hx
    · exact (continuousAt_id.eventually_ne h).mono fun _ hx => Or.inr ⟨hx, k, hk⟩
  simp only [one_div, ← neg_mul]
  refine ⟨⟨⟨hq.mono (fun _ h => Or.inl h), hq.mono fun _ h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
    hyn, hpn.mono fun _ h => Or.inl (by linarith),
    hpn.mono fun _ h => Or.inl (Real.rpow_pos_of_pos h _).ne'⟩, fun Φ hΦ => ⟨Or.inl hc.1, ?_⟩⟩
  change HasDerivAt (fun v => a ^ (p + (m + 1) * 2⁻¹) * Φ "I1" (v * (√(a + b * v ^ 2))⁻¹)) _ t
  have hD := ((hΦ.comp t (hasDerivAt_div_sqrt_add_mul_sq hqt)).const_mul
    (a ^ (p + (m + 1) * (2 : ℝ)⁻¹)))
  refine hD.congr_deriv ?_
  rw [hy]
  exact normalized_power_jacobian hc.1 hqt hF.1.self_of_nhds

private theorem positive_quadratic_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then 2 else 1
    let r := rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body := by
  simp [rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand, rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, realWithHeads_pow,
    pow_defined_iff_real, RealPowerIsDefined, Real.rpow_two, intValue_real_two]
  norm_num

private theorem negative_quadratic_coefficient_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then -1 else if s = "p" then 1 / 2 else 1
    let r := rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body := by
  simp [rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand, rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, realWithHeads_pow,
    pow_defined_iff_real, RealPowerIsDefined, Real.rpow_two, intValue_real_two, intValue_real_half_eq_none]
  norm_num
  intro k h
  have hnone : (none : Option ℤ) = some k := intValue_real_half_eq_none.symm.trans h
  cases hnone

end OSR.Rubi
