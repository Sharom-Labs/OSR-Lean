module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules014To015
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Real

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x^2)^p (c + d x^2)^q dx` for `2 (p + q + 1) + 1 = 0`, over ℝ: `1 - z` is
`c (a + b x^2)/(a (c + d x^2))`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 1.1.2.3 #31 for `(b c - a d)/a > 0`, over ℝ. -/
theorem rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormNondegenerate.heads rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormNondegenerate .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormNondegenerate.heads, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, p = k := by assumption
  have hb : ¬IsNonpositiveInteger (2⁻¹ : ℝ) := not_isNonpositiveInteger_of_pos (by norm_num)
  obtain rfl : q = -(k : ℝ) - 1 - 2⁻¹ := by linarith
  have hC : ∀ᶠ v in 𝓝 t, 0 < c + d * v ^ 2 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (c + d * v ^ 2) (-(k : ℝ) - 1 - 2⁻¹)).mono fun v h =>
        pos_of_pow_defined h (fun j h => by
      have : ((2 * (j + k + 1) : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective this
      omega)
  have hX0 : ∀ᶠ v in 𝓝 t, 0 ≤ v ^ 2 := .of_forall fun v => sq_nonneg v
  have ha : a ≠ 0 := by assumption
  have hc : c ≠ 0 := by assumption
  have hκ : 0 < (b * c + -(a * d)) * a⁻¹ := by assumption
  have d1 : (PowerExtension.realWithHeads E).powDefined a k := K.int_defined _ _ ha
  have d2 : (PowerExtension.realWithHeads E).powDefined c (k + 1) := by
    exact_mod_cast K.int_defined _ (k + 1) hc
  have e1 : c ^ ((k : ℝ) + 1) = c ^ k * c := by rw [Real.rpow_add_one hc, Real.rpow_intCast]
  have d3 : c ^ ((k : ℝ) + 1) ≠ 0 := by rw [e1]; exact mul_ne_zero (zpow_ne_zero _ hc) hc
  have h : ∀ᶠ v in 𝓝 t, 0 < c + d * v ^ 2 ∧
      0 ≤ c + d * v ^ 2 ∧
      0 < √(c + d * v ^ 2) ∧
      (a * d + -(b * c)) * v ^ 2 * ((c + d * v ^ 2)⁻¹ * a⁻¹) < 1 := by
    filter_upwards [hC, hX0] with v h1 hx
    refine ⟨h1, h1.le, Real.sqrt_pos.2 h1, ?_⟩
    have h3 : 0 ≤ (b * c + -(a * d)) * a⁻¹ * (v ^ 2 * (c + d * v ^ 2)⁻¹) := by positivity
    linarith
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (2⁻¹) (-(k : ℝ)) (3 * 2⁻¹) ((a * d + -(b *
      c)) * v ^ 2 * ((c + d * v ^ 2)⁻¹ * a⁻¹))) := by
    filter_upwards [h] with v hv
    exact (hypergeometric2F1Domain_of_lt_one hb (by ring) hv.2.2.2).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hzt := ht.2.2.2
  casesm* _ ∧ _
  have dY : HasDerivAt (fun v => v * (√(c + d * v ^ 2))⁻¹) ((2⁻¹) * (2 * c * (√(c + d * t ^ 2))⁻¹ *
      (c + d * t ^ 2)⁻¹)) t := by
    refine ((hasDerivAt_id' t).fun_mul ((hasDerivAt_const_add_mul_sq_real.sqrt (ne_of_gt (by assumption))).fun_inv
        (ne_of_gt (by assumption)))).congr_deriv ?_
    have hY2 : √(c + d * t ^ 2) ^ 2 = c + d * t ^ 2 := Real.sq_sqrt (le_of_lt (by assumption))
    generalize √(c + d * t ^ 2) = Y at *
    rw [← hY2]
    field_simp
    linear_combination hY2
  have dZ : HasDerivAt (fun v => (a * d + -(b * c)) * v ^ 2 * ((c + d * v ^ 2)⁻¹ * a⁻¹)) ((a * d +
      -(b * c)) * a⁻¹ * (c * (2 * t) / (c + d * t ^ 2) ^ 2)) t := by
    refine (((hasDerivAt_pow 2 t |>.congr_deriv (by norm_num : _ = 2 * t)).const_mul _).fun_mul
        (((((hasDerivAt_pow 2 t |>.congr_deriv (by norm_num : _ = 2 * t)).const_mul d).const_add
        c).fun_inv (ne_of_gt (by assumption))).mul_const _)).congr_deriv ?_
    field_simp
    ring
  have main := hasDerivAt_mul_hypergeometric2F1_comp_symm (p := (k : ℝ)) (c := 3 * 2⁻¹) (t := t)
    (z := fun v => (a * d + -(b * c)) * v ^ 2 * ((c + d * v ^ 2)⁻¹ * a⁻¹)) hb (by ring) hzt dY dZ
        (by
      generalize √(c + d * t ^ 2) = Y at *
      generalize eC : c + d * t ^ 2 = C at *
      field_simp)
  refine ((main.const_mul (a ^ k * (c ^ k * c)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · dsimp only
    rw [e1, Real.rpow_intCast]
    ring
  · rw [show 1 - (a * d + -(b * c)) * t ^ 2 * ((c + d * t ^ 2)⁻¹ * a⁻¹) =
      c * (a + b * t ^ 2) * ((c + d * t ^ 2)⁻¹ * a⁻¹) by
        have hC0 := ne_of_gt (by assumption : 0 < c + d * t ^ 2)
        generalize t ^ 2 = X at *
        generalize eC : c + d * X = C at *
        field_simp
        subst eC; ring,
      show (c + d * t ^ 2) ^ (-(k : ℝ) - 1 - 2⁻¹) =
        ((c + d * t ^ 2) ^ k)⁻¹ * (c + d * t ^ 2)⁻¹ * (√(c + d * t ^ 2))⁻¹ by
        rw [Real.sqrt_eq_rpow, one_div, Real.rpow_sub (by assumption), Real.rpow_sub_one (ne_of_gt
            (by assumption)),
          Real.rpow_neg (le_of_lt (by assumption)), Real.rpow_intCast]
        ring]
    simp only [Real.rpow_intCast, mul_zpow, inv_zpow]
    have z1 := zpow_ne_zero k ha
    have z2 := zpow_ne_zero k hc
    have z3 := zpow_ne_zero k (ne_of_gt (by assumption : 0 < c + d * t ^ 2))
    generalize a ^ k = X₁, c ^ k = X₂, (c + d * t ^ 2) ^ k = X₃ at *
    field_simp

/-- RUBI 1.1.2.3 #32 for `c/a > 0`, over ℝ. -/
theorem rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormNondegenerate.heads rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormNondegenerate .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormNondegenerate.heads, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q at *
  casesm* _ ∧ _
  have hp : ∀ k : ℤ, p ≠ k := by assumption
  have hq : ∀ k : ℤ, q ≠ k := by assumption
  have hκ : 0 < c * a⁻¹ := by assumption
  have a0 : a ≠ 0 := by assumption
  have c0 : c ≠ 0 := by assumption
  have hb : ¬IsNonpositiveInteger (2⁻¹ : ℝ) := not_isNonpositiveInteger_of_pos (by norm_num)
  have hA : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (a + b * v ^ 2) p).mono fun v h => pos_of_pow_defined h hp
  have hC : ∀ᶠ v in 𝓝 t, 0 < c + d * v ^ 2 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (c + d * v ^ 2) q).mono fun v h => pos_of_pow_defined h hq
  obtain rfl : q = -(2⁻¹ + p) - 1 := by linarith
  have h : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 ∧
      0 < c + d * v ^ 2 ∧
      0 < c * (a + b * v ^ 2) * ((c + d * v ^ 2)⁻¹ * a⁻¹) ∧
      (a * d + -(b * c)) * v ^ 2 * ((c + d * v ^ 2)⁻¹ * a⁻¹) = 1 - c * (a + b * v ^ 2) * ((c + d * v
          ^ 2)⁻¹ * a⁻¹) := by
    filter_upwards [hA, hC] with v h1 h2
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [show c * (a + b * v ^ 2) * ((c + d * v ^ 2)⁻¹ * a⁻¹) =
        c * a⁻¹ * ((a + b * v ^ 2) * (c + d * v ^ 2)⁻¹) by ring]
      positivity
    · field_simp
      ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (2⁻¹) (-p) (3 * 2⁻¹) ((a * d + -(b * c)) *
      v ^ 2 * ((c + d * v ^ 2)⁻¹ * a⁻¹))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.1
    have hv2 := hv.2.2.2
    exact (hypergeometric2F1Domain_of_lt_one hb (by ring) (by rw [hv2]; linarith)).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.1
  have hzt := ht.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => c * (a + b * v ^ 2) * ((c + d * v ^ 2)⁻¹ * a⁻¹)) (c * a⁻¹ * (2 * t
      * (b * c + -(a * d)) / (c + d * t ^ 2) ^ 2)) t := by
    refine ((hasDerivAt_const_add_mul_sq_real.const_mul _).fun_mul ((hasDerivAt_const_add_mul_sq_real.fun_inv (ne_of_gt (by
        assumption))).mul_const _)).congr_deriv ?_
    field_simp
    ring
  have dY : HasDerivAt (fun v => v * (a + b * v ^ 2) ^ p * ((c + d * v ^ 2) ^ (2⁻¹ + p))⁻¹) ((2⁻¹) *
      (2 * c * ((a + b * t ^ 2) ^ p * ((c + d * t ^ 2) ^ (2⁻¹ + p))⁻¹) * (c + d * t ^ 2)⁻¹) + p *
      ((c * a⁻¹ * (2 * t * (b * c + -(a * d)) / (c + d * t ^ 2) ^ 2)) / (c * (a + b * t ^ 2) * ((c +
      d * t ^ 2)⁻¹ * a⁻¹))) * (t * (a + b * t ^ 2) ^ p * ((c + d * t ^ 2) ^ (2⁻¹ + p))⁻¹)) t := by
    refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_rpow p hasDerivAt_const_add_mul_sq_real (by assumption))).fun_mul
      ((hasDerivAt_rpow (2⁻¹ + p) hasDerivAt_const_add_mul_sq_real (by assumption)).fun_inv (ne_of_gt
          (Real.rpow_pos_of_pos (by assumption) _)))).congr_deriv ?_
    have hY := Real.rpow_pos_of_pos (by assumption : 0 < c + d * t ^ 2) (2⁻¹ + p)
    generalize (a + b * t ^ 2) ^ p = X, (c + d * t ^ 2) ^ (2⁻¹ + p) = Y at *
    generalize eA : a + b * t ^ 2 = A at *
    generalize eC : c + d * t ^ 2 = C at *
    field_simp
    subst eA eC; ring
  have main := hasDerivAt_mul_base_power_mul_hypergeometric2F1_symm (p := p) (c := 3 * 2⁻¹) (z := fun v => (a * d + -(b * c)) * v ^ 2 *
      ((c + d * v ^ 2)⁻¹ * a⁻¹)) hb (by ring)
    (h.mono fun v hv => hv.2.2.2) hBt dB dY (by
      generalize (a + b * t ^ 2) ^ p = X, (c + d * t ^ 2) ^ (2⁻¹ + p) = Y at *
      generalize eC : c + d * t ^ 2 = C at *
      field_simp
      subst eC; ring)
  refine ((main.const_mul (c⁻¹)).congr_of_eventuallyEq (h.mono fun v hv => ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.1
    dsimp only
    ring
  · rw [rpow_eq_inv_rpow_mul_inv (by assumption : 0 < c + d * t ^ 2) rfl]
    field_simp

end

end OSR.Rubi
