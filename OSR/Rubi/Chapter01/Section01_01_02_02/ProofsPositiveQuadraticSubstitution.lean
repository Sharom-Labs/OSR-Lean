module

public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
public import OSR.HeadSemantics
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.RealPowers
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SubstitutionPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Normalizing a quadratic by `x / √(a + b x²)` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def Section01_01_02_02.normalizationQuadratic : Expr :=
  .app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))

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

/-- The quadratic need only be positive on the chosen real chart, not on the whole line. -/
def rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand : CalculusRule :=
  { rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution with
    id := "integration.rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand"
    conditions := [.gt (.var "a") (.int 0)]
    offCutReal := [Section01_01_02_02.normalizationQuadratic]
    description := "Normalize the quadratic power on the positive-radicand chart" }

def rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand.heads : List HeadSemantics := []

theorem rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand_holds_real :
    rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand.heads], fun E _ => ⟨?_, ?_⟩⟩
  · intro env hc hF
    have ha := hc _ (List.mem_singleton.2 rfl)
    read_rule at ha
    have ha' : 0 < env "a" := ha
    have hn : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < env "a" + env "b" * x ^ 2 :=
      (show ContinuousAt (fun x : ℝ => env "a" + env "b" * x ^ 2) 0 by fun_prop).eventually
        (lt_mem_nhds (by simpa using ha'))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hn
    let t := δ / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have hq := hball (show t ∈ Metric.ball 0 δ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
      dsimp [t]
      linarith)
    refine ⟨t, ?_⟩
    have hp := ((show ContinuousAt (fun x : ℝ => env "a" + env "b" * x ^ 2) t by fun_prop).eventually
        (lt_mem_nhds hq)).and (lt_mem_nhds ht)
    filter_upwards [hp] with x hx
    apply (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2
    simp only [rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand, rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution, Section01_01_02_02.normalizationQuadratic]
    read_rule
    simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, pow_defined_iff_real,
      RealPowerIsDefined, realWithHeads_pow, Real.rpow_two, intValue_real_two]
    refine ⟨⟨Or.inl hx.2, Or.inr (Or.inl hx.2), Or.inl hx.1⟩, ?_⟩
    simp [DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, realWithHeads_pow, Real.rpow_two,
      intValue_real_two, hx.1]
  · intro env hc t hF
    simp [rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand, rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution, Section01_01_02_02.normalizationQuadratic, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf,
      realWithHeads_pow, pow_defined_iff_real, Real.rpow_two, Real.rpow_one, Real.rpow_neg_one,
      intValue_real_two, intValue_real_neg_one, ← one_div, intValue_real_half_eq_none,
      RealPowerIsDefined, ← Real.sqrt_eq_rpow] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "m" = m, env "p" = p at *
    let y := t * (√(a + b * t ^ 2))⁻¹
    have hhalf : ¬ ∃ k : ℤ, (1 / 2 : ℝ) = k := by
      rintro ⟨k, hk⟩
      have hki : intValue? (1 / 2 : ℝ) = some k := (intValue?_eq_some_iff _ _).2 hk
      rw [intValue_real_half_eq_none] at hki
      contradiction
    have hq : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 :=
      hF.2.mono fun _ h => h.resolve_right fun hh => hhalf hh.2
    have hqt := hq.self_of_nhds
    have hy := normalized_quadratic hqt
    have hp : 0 < 1 + -b * y ^ 2 := hy ▸ mul_pos hc (inv_pos.mpr hqt)
    have hpn : ∀ᶠ x in 𝓝 y, 0 < 1 + -b * x ^ 2 :=
      (show ContinuousAt (fun x : ℝ => 1 + -b * x ^ 2) y by fun_prop).eventually (lt_mem_nhds hp)
    have hyt : RealPowerIsDefined y m := (positive_scale_power
      (inv_pos.mpr (Real.sqrt_pos.2 hqt)) hF.1.1.self_of_nhds).1
    have hyn : ∀ᶠ x in 𝓝 y, RealPowerIsDefined x m := by
      rcases hyt with h | ⟨h, k, hk⟩
      · exact (lt_mem_nhds h).mono fun _ hx => Or.inl hx
      · exact (continuousAt_id.eventually_ne h).mono fun _ hx => Or.inr ⟨hx, k, hk⟩
    simp only [one_div, ← neg_mul]
    refine ⟨⟨⟨hq.mono (fun _ h => Or.inl h), hq.mono fun _ h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
      hyn, hpn.mono fun _ h => Or.inl (by linarith),
      hpn.mono fun _ h => Or.inl (Real.rpow_pos_of_pos h _).ne'⟩, fun Φ hΦ => ⟨Or.inl hc, ?_⟩⟩
    change HasDerivAt (fun v => a ^ (p + (m + 1) * 2⁻¹) * Φ "I1" (v * (√(a + b * v ^ 2))⁻¹)) _ t
    have hD := ((hΦ.comp t (hasDerivAt_div_sqrt_add_mul_sq hqt)).const_mul
      (a ^ (p + (m + 1) * (2 : ℝ)⁻¹)))
    refine hD.congr_deriv ?_
    rw [hy]
    exact normalized_power_jacobian hc hqt hF.1.1.self_of_nhds

private theorem positive_quadratic_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then 2 else 1
    let r := rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutReal) := by
  simp [rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPositiveRadicand, rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution, Section01_01_02_02.normalizationQuadratic,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, undefinedOnBranchCutsOf, realWithHeads_pow,
    pow_defined_iff_real, RealPowerIsDefined, Real.rpow_two, intValue_real_two]
  norm_num

end OSR.Rubi
