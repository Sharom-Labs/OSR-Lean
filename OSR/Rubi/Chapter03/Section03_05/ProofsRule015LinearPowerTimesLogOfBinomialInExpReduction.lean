module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules004To044AndUnreleasedRules041To043
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmParts
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `S (ln (d + e Y) - ln (1 + e/d Y))/C + Φ`: the difference of the logarithms is locally constant. -/
theorem Section03_05.hasDerivAt_parts_ln_rescaled_argument {𝕜 : Type} [NontriviallyNormedField 𝕜] {l₁ l₂ S Y Φ : 𝕜 → 𝕜} {C d e s y t : 𝕜} (hd : d ≠ 0)
    (hC : C ≠ 0) (h0 : d + e * Y t ≠ 0) (h₁ : HasDerivAt l₁ (d + e * Y t)⁻¹ (d + e * Y t))
    (h₂ : HasDerivAt l₂ (1 + e * d⁻¹ * Y t)⁻¹ (1 + e * d⁻¹ * Y t)) (hY : HasDerivAt Y y t)
    (hS : HasDerivAt S (C * s) t) (hΦ : HasDerivAt Φ (s * l₂ (1 + e * d⁻¹ * Y t)) t) :
    HasDerivAt (fun v => S v * l₁ (d + e * Y v) * C⁻¹ + -(S v * l₂ (1 + e * d⁻¹ * Y v) * C⁻¹) + Φ v)
      (s * l₁ (d + e * Y t)) t := by
  have h3 : HasDerivAt (fun v => l₁ (d + e * Y v)) _ t :=
    hasDerivAt_fun_comp (f := fun v => d + e * Y v) h₁ ((hY.const_mul e).const_add d)
  have h4 : HasDerivAt (fun v => l₂ (1 + e * d⁻¹ * Y v)) _ t :=
    hasDerivAt_fun_comp (f := fun v => 1 + e * d⁻¹ * Y v) h₂ ((hY.const_mul (e * d⁻¹)).const_add 1)
  refine ((((hS.fun_mul h3).mul_const C⁻¹).fun_add ((hS.fun_mul h4).mul_const C⁻¹).fun_neg).fun_add hΦ).congr_deriv ?_
  have h5 : 1 + e * d⁻¹ * Y t = (d + e * Y t) * d⁻¹ := by field_simp
  rw [h5]
  field_simp
  ring

/-- The derivative of `(f + g x) ^ (m + 1)`. -/
theorem Section03_05.hasDerivAt_linear_power_add_one {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {f g m t : 𝕜} (h : P.powDefined (f + g * t) m) :
    HasDerivAt (fun v => P.pow (f + g * v) (m + 1)) (g * (m + 1) * P.pow (f + g * t) m) t := by
  have h0 := K.ne_zero _ _ h
  have h1 : P.pow (f + g * t) (m + 1) = P.pow (f + g * t) m * (f + g * t) := by
    simpa using K.pow_add_int _ m 1 h0
  refine (K.hasDerivAt_affine_pow_div (by simpa using K.shift_defined _ _ 1 h)).congr_deriv ?_
  rw [h1]
  field_simp

/-- RUBI 3.5 #8, with `ln |·|` over ℝ. -/
theorem rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReductionRealForm_holds_real : rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReductionRealForm.HoldsForAllExponentsWithHeads rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    have B := ExponentialBaseLaws.real E
    have C := TrigAndExpLaws.realWithHeads E
    simp [rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "F" = F at *
    obtain ⟨m1, g0, d0⟩ := hcs
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have w := hF.self_of_nhds
    have hq : HasDerivAt (fun v => c * (a + b * v)) _ t := (((hasDerivAt_id' t).const_mul b).const_add a).const_mul c
    have hY := hasDerivAt_pow_of_hasDerivAt K (B.hasDerivAt_pow_comp C hq (hF.mono fun v w => w.2.1.1)) w.2.1.2
    have shift : ∀ v, (PowerExtension.realWithHeads E).powDefined (f + g * v) m → (PowerExtension.realWithHeads E).powDefined (f + g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w0 := L.ln_ne _ w.2.2
    have h2 : ∀ y : ℝ, d + e * y ≠ 0 → 1 + e * d⁻¹ * y ≠ 0 := fun y h h1 => h (by
      have : d + e * y = d * (1 + e * d⁻¹ * y) := by field_simp
      rw [this, h1, mul_zero])
    refine ⟨hF.mono fun v w => ⟨w.1, ⟨.inl d0, w.2.1⟩, h2 _ (L.ln_ne _ w.2.2)⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => ⟨⟨⟨shift v w.1, w.2⟩, .inl ⟨g0, m0⟩⟩, ⟨shift v w.1, ⟨.inl d0, w.2.1⟩, h2 _ (L.ln_ne _ w.2.2)⟩, .inl ⟨g0, m0⟩⟩, ?_⟩⟩
    exact Section03_05.hasDerivAt_parts_ln_rescaled_argument d0 (mul_ne_zero g0 m0) w0 (L.ln _ w.2.2) (Real.hasDerivAt_log (h2 _ w0)) hY
      (Section03_05.hasDerivAt_linear_power_add_one K w.1) hΦ⟩

/-- RUBI 3.5 #8, off the branch cuts. -/
theorem rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReduction_holds_complex : rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReduction.HoldsForAllExponentsWithHeads rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReduction.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReduction.heads])
    (fun E _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      obtain ⟨-, hv⟩ := hasNonzeroDerivativeNear_of_variesWithVariableUnderConditions hcs
        (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))))
        (by decide) (hF.mono fun v h => (definedWithPowers_of_containsSubterm rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReduction.body (by decide)).1 h)
      simp [rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, -eventually_and] at hcs hF hv ⊢
      refine ⟨hF.mono fun v w => ⟨.inl hcs.2.2.1, w.2.1⟩, (hv.const_mul (inv_ne_zero hcs.2.2.1)).congr fun v => ?_⟩
      have := hcs.2.2.1
      simp [PowerExtension.complexWithHeads, Complex.cpow_neg_one]
      field_simp) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    have B := ExponentialBaseLaws.complex_away_from_log_cut E
    have C := TrigAndExpLaws.complex_away_from_log_cut E
    simp [rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "F" = F at *
    obtain ⟨m1, g0, d0, -⟩ := hcs
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have w := hF.self_of_nhds
    have hq : HasDerivAt (fun v => c * (a + b * v)) _ t := (((hasDerivAt_id' t).const_mul b).const_add a).const_mul c
    have hY := hasDerivAt_pow_of_hasDerivAt K (B.hasDerivAt_pow_comp C hq (hF.mono fun v w => w.2.1.1)) w.2.1.2
    have shift : ∀ v, (powerAwayFromLogCut E).powDefined (f + g * v) m → (powerAwayFromLogCut E).powDefined (f + g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w0 := L.ln_ne _ w.2.2
    have z := hD.self_of_nhds
    refine ⟨by filter_upwards [hF, hD] with v w z; exact ⟨w.1, ⟨.inl d0, w.2.1⟩, z.1⟩, fun Φ hΦ =>
      ⟨by filter_upwards [hF, hD] with v w z; exact ⟨⟨⟨shift v w.1, w.2⟩, .inl ⟨g0, m0⟩⟩, ⟨shift v w.1, ⟨.inl d0, w.2.1⟩, z.1⟩, .inl ⟨g0, m0⟩⟩, ?_⟩⟩
    exact Section03_05.hasDerivAt_parts_ln_rescaled_argument d0 (mul_ne_zero g0 m0) w0 (L.ln _ w.2.2) (L.ln _ z.1) hY (Section03_05.hasDerivAt_linear_power_add_one K w.1) hΦ

end OSR.Rubi
