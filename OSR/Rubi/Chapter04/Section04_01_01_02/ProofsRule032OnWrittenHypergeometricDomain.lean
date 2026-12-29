module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRule032
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Real

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.2: proofs (core v2 layout, docs/core-v2.md)

`∫ (g cos u)^p (a + b sin u)^m dx` for `m + p + 1 = 0`, over ℝ: `1 - z` is
`-(a - b) (1 - sin u)/((a + b) (1 + sin u))`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The written real hypergeometric formula, including nonnegative integral order. -/
def rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerateOnWrittenHypergeometricDomain : CalculusRule := { rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerate with
  id := "integration.rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerateOnWrittenHypergeometricDomain"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:32"
  conditions := [
    .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
    .ne (.var "f") (.int 0), .or (.nint (.var "m")) (.gt (.var "m") (.int (-1))),
    .gt (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int 2))] }

noncomputable def rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerateOnWrittenHypergeometricDomain.heads : List HeadSemantics := rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerate.heads

/-- RUBI 4.1.1.2 #32 for `a^2 < b^2`, over ℝ. -/
theorem rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerateOnWrittenHypergeometricDomain_holds_real :
    rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerateOnWrittenHypergeometricDomain.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerateOnWrittenHypergeometricDomain.heads .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerateOnWrittenHypergeometricDomain.heads, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerate.heads, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerateOnWrittenHypergeometricDomain, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "p" =
      p at *
  casesm* _ ∧ _
  have hm : (∀ k : ℤ, m ≠ k) ∨ -1 < m := by assumption
  have hab : a ^ 2 < b ^ 2 := by assumption
  have f0 : f ≠ 0 := by assumption
  have hκ : 0 < (b + -a) * (a + b) := by linarith
  have k1 := left_ne_zero_of_mul hκ.ne'
  have k2 := right_ne_zero_of_mul hκ.ne'
  have hb : ¬IsNonpositiveInteger (m + 1) := hm.elim
    (fun hm => not_isNonpositiveInteger_of_not_int fun k h => hm (k - 1) (by push_cast; linarith))
    (fun hm => not_isNonpositiveInteger_of_pos (by linarith))
  have hm1 : m + 1 ≠ 0 := fun h => hb ⟨0, by simpa using h⟩
  obtain rfl : p = -(m + 1) := by linarith
  have hC : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined
      (g * Real.cos (e + f * v)) (-(m + 1)) := by assumption
  have hA : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined
      (a + b * Real.sin (e + f * v)) m := by assumption
  have hCp := hC.mono fun _ h => K.defined_of_eq_add_int (q := -(m + 1) + -1) (-1) h (by simp)
  have hAp := hA.mono fun _ h => K.defined_add_one h
  have hCn := hC.mono fun _ h => K.ne_zero _ _ h
  have hAn := hA.mono fun _ h => K.ne_zero _ _ h
  have g0 : g ≠ 0 := left_ne_zero_of_mul hCn.self_of_nhds
  have du : HasDerivAt (fun v => e + f * v) f t := hasDerivAt_const_add_mul_real
  have h : ∀ᶠ v in 𝓝 t, g * Real.cos (e + f * v) ≠ 0 ∧
      a + b * Real.sin (e + f * v) ≠ 0 ∧
      0 < 1 + Real.sin (e + f * v) ∧
      0 < 1 + -Real.sin (e + f * v) ∧
      Real.cos (e + f * v) ≠ 0 ∧
      0 < (b + -a) * (1 + -Real.sin (e + f * v)) * ((1 + Real.sin (e + f * v))⁻¹ * (a + b)⁻¹) ∧
      2 * (a + b * Real.sin (e + f * v)) * ((1 + Real.sin (e + f * v))⁻¹ * (a + b)⁻¹) = 1 - (b + -a)
          * (1 + -Real.sin (e + f * v)) * ((1 + Real.sin (e + f * v))⁻¹ * (a + b)⁻¹) := by
    filter_upwards [hCn, hAn] with v h1 h2
    have h3 : Real.cos (e + f * v) ≠ 0 := right_ne_zero_of_mul h1
    have h4 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one (Real.sin (e + f * v))).1 (by
      have := Real.sin_sq_add_cos_sq (e + f * v)
      have := pow_pos (abs_pos.2 h3) 2
      rw [sq_abs] at this
      linarith))
    have h5 : 0 < 1 + Real.sin (e + f * v) := by linarith [h4.1]
    have h6 : 0 < 1 + -Real.sin (e + f * v) := by linarith [h4.2]
    refine ⟨h1, h2, h5, h6, h3, ?_, ?_⟩
    · rw [show (b + -a) * (1 + -Real.sin (e + f * v)) * ((1 + Real.sin (e + f * v))⁻¹ * (a + b)⁻¹) =
        (b + -a) * (a + b) * ((1 + -Real.sin (e + f * v)) * (1 + Real.sin (e + f * v))⁻¹) *
          ((a + b)⁻¹) ^ 2 by field_simp]
      positivity
    · field_simp
      ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (m + 1) (-(-(m * 2⁻¹ + 1))) (m + 2) (2 *
      (a + b * Real.sin (e + f * v)) * ((1 + Real.sin (e + f * v))⁻¹ * (a + b)⁻¹))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.2.2.2.1
    have hv2 := hv.2.2.2.2.2.2
    exact (hypergeometric2F1Domain_of_lt_one hb (by ring) (by rw [hv2]; linarith)).symm
  simp only [neg_neg] at h'
  have h'' := h.and (h'.and (hCp.and hAp))
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.2.2.2.1
  have hzt := ht.2.2.2.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => (b + -a) * (1 + -Real.sin (e + f * v)) * ((1 + Real.sin (e + f *
      v))⁻¹ * (a + b)⁻¹)) ((b + -a) * (a + b)⁻¹ * (-(2 * f * Real.cos (e + f * t)) / (1 + Real.sin
      (e + f * t)) ^ 2)) t := by
    refine ((du.sin.fun_neg.const_add 1 |>.const_mul (b + -a)).fun_mul (((du.sin.const_add
        1).fun_inv (ne_of_gt (by assumption))).mul_const _)).congr_deriv ?_
    field_simp
    ring
  have dY : HasDerivAt (fun v => (g * Real.cos (e + f * v)) ^ (-(m + 1) + -1) * (a + b * Real.sin (e
      + f * v)) ^ (m + 1) *
      ((1 + Real.sin (e + f * v)) * ((a + b) * (b + -a)⁻¹))) ((m + 1) * ((g * Real.cos (e + f * t))
          ^ (-(m + 1) + -1) * (a + b * Real.sin (e + f * t)) ^ m * ((a + b) * f * Real.cos (e + f *
          t))) + (-(m * 2⁻¹ + 1)) * (((b + -a) * (a + b)⁻¹ * (-(2 * f * Real.cos (e + f * t)) / (1 +
          Real.sin (e + f * t)) ^ 2)) / ((b + -a) * (1 + -Real.sin (e + f * t)) * ((1 + Real.sin (e
          + f * t))⁻¹ * (a + b)⁻¹))) * ((g * Real.cos (e + f * t)) ^ (-(m + 1) + -1) * (a + b *
          Real.sin (e + f * t)) ^ (m + 1) *
      ((1 + Real.sin (e + f * t)) * ((a + b) * (b + -a)⁻¹)))) t := by
    have dC := K.hasDerivAt_comp_div (f := fun v => g * Real.cos (e + f * v)) (p := -(m + 1) + -1) hCp.self_of_nhds (du.cos.const_mul g)
    have dA := K.hasDerivAt_comp_div (f := fun v => a + b * Real.sin (e + f * v)) (p := m + 1) hAp.self_of_nhds ((du.sin.const_mul b).const_add a)
    refine ((dC.fun_mul dA).fun_mul ((du.sin.const_add 1).mul_const _)).congr_deriv ?_
    simp only [pow_realWithHeads]
    rw [Real.rpow_add_one (hAn.self_of_nhds)]
    generalize (g * Real.cos (e + f * t)) ^ (-(m + 1) + -1) = X, (a + b * Real.sin (e + f * t)) ^ m
        = Y
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.cos (e + f * t) / (1 + Real.sin (e + f * t)) := ⟨_, rfl⟩
    have ρ0 : ρ ≠ 0 := by
      rw [hρ]; exact div_ne_zero (by assumption) (ne_of_gt (by assumption))
    have hs2 := Real.sin_sq_add_cos_sq (e + f * t)
    generalize Real.sin (e + f * t) = s at *
    generalize Real.cos (e + f * t) = c at *
    have hρ1 : 1 + ρ ^ 2 ≠ 0 := by positivity
    have w0 : 1 + s ≠ 0 := by positivity
    obtain rfl : c = ρ * (1 + s) := by rw [hρ]; field_simp
    have e3 : (1 + s) * ((1 + ρ ^ 2) * (1 + s) - 2) = 0 := by linear_combination hs2
    obtain rfl : s = 2 / (1 + ρ ^ 2) - 1 := by
      have := (mul_eq_zero.1 e3).resolve_left w0
      field_simp
      linarith
    rw [show 1 + -(2 / (1 + ρ ^ 2) - 1) = 2 * ρ ^ 2 / (1 + ρ ^ 2) by field_simp; ring,
      show 1 + (2 / (1 + ρ ^ 2) - 1) = 2 / (1 + ρ ^ 2) by ring]
    generalize eA : a + b * (2 / (1 + ρ ^ 2) - 1) = A at *
    generalize eD : a + b = D at *
    generalize eN : b + -a = N at *
    field_simp
    subst eA eD eN
    field_simp
    ring
  have main := hasDerivAt_mul_base_power_mul_hypergeometric2F1_symm (p := (-(m * 2⁻¹ + 1))) (c := m + 2) (z := fun v => 2 * (a + b *
      Real.sin (e + f * v)) * ((1 + Real.sin (e + f * v))⁻¹ * (a + b)⁻¹)) hb (by ring)
    (h.mono fun v hv => hv.2.2.2.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (hAn.self_of_nhds)]
      generalize (g * Real.cos (e + f * t)) ^ (-(m + 1) + -1) = X, (a + b * Real.sin (e + f * t)) ^
          m = Y
      field_simp
      ring)
  refine ((main.const_mul (g * ((m + 1)⁻¹ * ((a + b)⁻¹ * f⁻¹)))).congr_of_eventuallyEq (h.mono fun v
      hv => ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.2.2.2.1
    dsimp only
    have hv3 := hv.2.2.1
    have hv4 := hv.2.2.2.1
    rw [neg_neg, Real.rpow_neg hv1.le, inv_inv, Real.rpow_add_one hv1.ne']
    field_simp
  · rw [show (g * Real.cos (e + f * t)) ^ (-(m + 1)) =
      (g * Real.cos (e + f * t)) ^ (-(m + 1) + -1) * (g * Real.cos (e + f * t)) by
        rw [← Real.rpow_add_one hCn.self_of_nhds]; congr 1; ring]
    field_simp

/-- Integral order and zero offset on a negative sine-base component of the source. -/
theorem rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerateOnWrittenHypergeometricDomain_instance :
    let r := rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerateOnWrittenHypergeometricDomain
    let env : String → ℝ := fun k =>
      if k = "a" then 0 else if k = "e" then -(Real.pi / 4) else if k = "m" then 2
      else if k = "p" then -3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) r.body := by
  have hp : 0 < Real.sqrt 2 / 2 := by positivity
  norm_num [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerateOnWrittenHypergeometricDomain,
    rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    intValue?_eq_some_iff, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, hp.ne', hp]
  exact .inr ⟨2, by norm_num⟩

end

end OSR.Rubi
