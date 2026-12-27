module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRule024AndUnreleasedRule019
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Real

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.1: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x + c x^2)^p dx` for `c < 0`, over ℝ: with `q^2 = b^2 - 4 a c`, `1 - z` is
`(q - b - 2 c x)/(2 q)`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 1.2.1.1 #19 for `c < 0`, over ℝ. -/
theorem rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate.heads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate.heads, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd,
      K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  casesm* _ ∧ _
  have hp : ∀ k : ℤ, p ≠ k := fun k h => by
    have h4 : ∀ k : ℤ, 4 * p ≠ k := by assumption
    exact h4 (4 * k) (by push_cast; rw [h])
  have hc : c < 0 := by assumption
  have hn1 : p + 1 ≠ 0 := fun h => hp (-1) (by push_cast; linarith)
  have hb : ¬IsNonpositiveInteger (p + 1) := not_isNonpositiveInteger_of_not_int fun k h => hp (k - 1) (by push_cast; linarith)
  have hC : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (a + b * v + c * v ^ 2) p).mono fun v h => pos_of_pow_defined h
        hp
  have hab : 4 * a * c < b ^ 2 := by
    have h := hC.self_of_nhds
    nlinarith [sq_nonneg (b + 2 * c * t)]
  have hab' := hab.le
  have hq0 : 0 < √(b ^ 2 + -(4 * a * c)) := Real.sqrt_pos.2 (by linarith)
  have hq : √(b ^ 2 + -(4 * a * c)) ^ 2 = b ^ 2 + -(4 * a * c) := Real.sq_sqrt (by linarith)
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  have hQ : ∀ v : ℝ, a + b * v + c * v ^ 2 =
      (q + -b + -(2 * c * v)) * (b + q + 2 * c * v) / (-(4 * c)) := fun v => by
    field_simp; linear_combination hq
  have h : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 ∧
      0 < q + -b + -(2 * c * v) ∧
      0 < b + q + 2 * c * v ∧
      0 < (q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹) ∧
      (b + q + 2 * c * v) * (q⁻¹ * 2⁻¹) = 1 - (q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹) := by
    filter_upwards [hC] with v h1
    have h2 : 0 < (q + -b + -(2 * c * v)) * (b + q + 2 * c * v) := by
      rw [hQ] at h1
      have := mul_pos h1 (by linarith : 0 < -(4 * c))
      rwa [div_mul_cancel₀ _ (by linarith : -(4 * c) ≠ 0)] at this
    have h3 : 0 < q + -b + -(2 * c * v) := by
      by_contra h
      nlinarith [mul_nonneg (not_lt.1 h |> neg_nonneg.2) (by linarith : 0 ≤ b + q + 2 * c * v)]
    have h4 : 0 < b + q + 2 * c * v := pos_of_mul_pos_right h2 h3.le
    refine ⟨h1, h3, h4, by positivity, ?_⟩
    field_simp
    ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (-p) (p + 1) (p + 2) ((b + q + 2 * c * v)
      * (q⁻¹ * 2⁻¹))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.2.1
    have hv2 := hv.2.2.2.2
    exact hypergeometric2F1Domain_of_lt_one hb (by ring) (by rw [hv2]; linarith)
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.2.1
  have hzt := ht.2.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => (q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹)) (-(2 * c) * (q⁻¹ * 2⁻¹)) t
      := by
    exact (((hasDerivAt_id' t).const_mul (2 * c)).fun_neg.const_add (q + -b)).mul_const _
        |>.congr_deriv (by ring)
  have dY : HasDerivAt (fun v => (a + b * v + c * v ^ 2) ^ (p + 1) * (2 * q * (q + -b + -(2 * c *
      v))⁻¹)) ((p + 1) * (-q * (a + b * t + c * t ^ 2) ^ p) + p * ((-(2 * c) * (q⁻¹ * 2⁻¹)) / ((q +
      -b + -(2 * c * t)) * (q⁻¹ * 2⁻¹))) * ((a + b * t + c * t ^ 2) ^ (p + 1) * (2 * q * (q + -b +
      -(2 * c * t))⁻¹))) t := by
    refine ((hasDerivAt_rpow (p + 1) hasDerivAt_quadratic_real (by assumption)).fun_mul
      ((((((hasDerivAt_id' t).const_mul (2 * c)).fun_neg.const_add (q + -b))).fun_inv (ne_of_gt (by
          assumption))).const_mul (2 * q))).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t + c * t ^ 2))]
    generalize (a + b * t + c * t ^ 2) ^ p = Y
    rw [hQ t]
    generalize eL : q + -b + -(2 * c * t) = L at *
    generalize eM : b + q + 2 * c * t = M at *
    field_simp
    subst eL eM; ring
  have main := hasDerivAt_mul_base_power_mul_hypergeometric2F1 (p := p) (c := p + 2) (z := fun v => (b + q + 2 * c * v) * (q⁻¹ * 2⁻¹))
      hb (by ring)
    (h.mono fun v hv => hv.2.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t + c * t ^ 2))]
      generalize (a + b * t + c * t ^ 2) ^ p = Y
      rw [hQ t]
      generalize eL : q + -b + -(2 * c * t) = L at *
      generalize eM : b + q + 2 * c * t = M at *
      field_simp
      subst eL eM; ring)
  refine ((main.const_mul (-((p + 1)⁻¹ * q⁻¹))).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.2.1
    dsimp only
    rw [Real.rpow_add_one hv1.ne']
    have hv2 := hv.2.1
    generalize ((q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹)) ^ p = X
    generalize realHypergeometric2F1 _ _ _ _ = Z
    field_simp
  · field_simp

/-- RUBI release 1.2.1.1 #24 for `c < 0`, over ℝ. -/
theorem rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerate.heads rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerate .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerate.heads, rubi01_02_01_01Rule024QuadraticPowerClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  casesm* _ ∧ _
  have hp : ∀ k : ℤ, p ≠ k := fun k h => by
    have h4 : ∀ k : ℤ, 4 * p ≠ k := by assumption
    exact h4 (4 * k) (by push_cast; rw [h])
  have hc : c < 0 := by assumption
  have hn1 : p + 1 ≠ 0 := fun h => hp (-1) (by push_cast; linarith)
  have hb : ¬IsNonpositiveInteger (p + 1) := not_isNonpositiveInteger_of_not_int fun k h => hp (k - 1) (by push_cast; linarith)
  have hC : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (a + b * v + c * v ^ 2) p).mono fun v h => pos_of_pow_defined h
        hp
  have hab : 4 * a * c < b ^ 2 := by
    have h := hC.self_of_nhds
    nlinarith [sq_nonneg (b + 2 * c * t)]
  have hab' := hab.le
  have hq0 : 0 < √(b ^ 2 + -(4 * a * c)) := Real.sqrt_pos.2 (by linarith)
  have hq : √(b ^ 2 + -(4 * a * c)) ^ 2 = b ^ 2 + -(4 * a * c) := Real.sq_sqrt (by linarith)
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  have hQ : ∀ v : ℝ, a + b * v + c * v ^ 2 =
      (q + -b + -(2 * c * v)) * (b + q + 2 * c * v) / (-(4 * c)) := fun v => by
    field_simp; linear_combination hq
  have h : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 ∧
      0 < q + -b + -(2 * c * v) ∧
      0 < b + q + 2 * c * v ∧
      0 < (q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹) ∧
      (b + q + 2 * c * v) * (q⁻¹ * 2⁻¹) = 1 - (q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹) := by
    filter_upwards [hC] with v h1
    have h2 : 0 < (q + -b + -(2 * c * v)) * (b + q + 2 * c * v) := by
      rw [hQ] at h1
      have := mul_pos h1 (by linarith : 0 < -(4 * c))
      rwa [div_mul_cancel₀ _ (by linarith : -(4 * c) ≠ 0)] at this
    have h3 : 0 < q + -b + -(2 * c * v) := by
      by_contra h
      nlinarith [mul_nonneg (not_lt.1 h |> neg_nonneg.2) (by linarith : 0 ≤ b + q + 2 * c * v)]
    have h4 : 0 < b + q + 2 * c * v := pos_of_mul_pos_right h2 h3.le
    refine ⟨h1, h3, h4, by positivity, ?_⟩
    field_simp
    ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (-p) (p + 1) (p + 2) ((b + q + 2 * c * v)
      * (q⁻¹ * 2⁻¹))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.2.1
    have hv2 := hv.2.2.2.2
    exact hypergeometric2F1Domain_of_lt_one hb (by ring) (by rw [hv2]; linarith)
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.2.1
  have hzt := ht.2.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => (q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹)) (-(2 * c) * (q⁻¹ * 2⁻¹)) t
      := by
    exact (((hasDerivAt_id' t).const_mul (2 * c)).fun_neg.const_add (q + -b)).mul_const _
        |>.congr_deriv (by ring)
  have dY : HasDerivAt (fun v => (a + b * v + c * v ^ 2) ^ (p + 1) * (2 * q * (q + -b + -(2 * c *
      v))⁻¹)) ((p + 1) * (-q * (a + b * t + c * t ^ 2) ^ p) + p * ((-(2 * c) * (q⁻¹ * 2⁻¹)) / ((q +
      -b + -(2 * c * t)) * (q⁻¹ * 2⁻¹))) * ((a + b * t + c * t ^ 2) ^ (p + 1) * (2 * q * (q + -b +
      -(2 * c * t))⁻¹))) t := by
    refine ((hasDerivAt_rpow (p + 1) hasDerivAt_quadratic_real (by assumption)).fun_mul
      ((((((hasDerivAt_id' t).const_mul (2 * c)).fun_neg.const_add (q + -b))).fun_inv (ne_of_gt (by
          assumption))).const_mul (2 * q))).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t + c * t ^ 2))]
    generalize (a + b * t + c * t ^ 2) ^ p = Y
    rw [hQ t]
    generalize eL : q + -b + -(2 * c * t) = L at *
    generalize eM : b + q + 2 * c * t = M at *
    field_simp
    subst eL eM; ring
  have main := hasDerivAt_mul_base_power_mul_hypergeometric2F1 (p := p) (c := p + 2) (z := fun v => (b + q + 2 * c * v) * (q⁻¹ * 2⁻¹))
      hb (by ring)
    (h.mono fun v hv => hv.2.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t + c * t ^ 2))]
      generalize (a + b * t + c * t ^ 2) ^ p = Y
      rw [hQ t]
      generalize eL : q + -b + -(2 * c * t) = L at *
      generalize eM : b + q + 2 * c * t = M at *
      field_simp
      subst eL eM; ring)
  refine ((main.const_mul (-((p + 1)⁻¹ * q⁻¹))).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.2.1
    dsimp only
    rw [Real.rpow_add_one hv1.ne']
    have hv2 := hv.2.1
    generalize ((q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹)) ^ p = X
    generalize realHypergeometric2F1 _ _ _ _ = Z
    field_simp
  · field_simp

end

end OSR.Rubi
