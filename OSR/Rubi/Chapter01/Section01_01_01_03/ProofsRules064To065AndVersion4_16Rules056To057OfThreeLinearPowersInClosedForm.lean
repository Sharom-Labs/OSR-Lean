module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules064To065AndVersion4_16Rules056To057
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Real

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x)^m (c + d x)^n (e + f x)^p dx` for `m + n + p + 2 = 0`, over ℝ: `1 - z` is
`(b e - a f) (c + d x)/((b c - a d) (e + f x))`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 1.1.1.3 #56 for `(d e - c f)/(b c - a d) ≥ 0`, over ℝ. -/
theorem rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormNondegenerate.heads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormNondegenerate .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd,
      K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have hm : ∀ k : ℤ, m ≠ k := by assumption
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = k := by assumption
  have hD : b * c + -(a * d) ≠ 0 := by assumption
  have hΔ : b * e + -(a * f) ≠ 0 := by assumption
  have hs : 0 ≤ (d * e + -(c * f)) * (b * c + -(a * d))⁻¹ := by
    have h1 : 0 < (d * e + -(c * f)) * (b * c + -(a * d))⁻¹ ∨ d * e + -(c * f) = 0 ∨
      b * c + -(a * d) = 0 := by assumption
    rcases h1 with h | h | h
    · exact h.le
    · rw [h, zero_mul]
    · exact absurd h hD
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linarith)
  have hb : ¬IsNonpositiveInteger (m + 1) := not_isNonpositiveInteger_of_not_int fun k h => hm (k - 1) (by push_cast; linarith)
  obtain rfl : p = -(m + 1) - 1 - k := by linarith
  have hA : ∀ᶠ v in 𝓝 t, 0 < a + b * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (a + b * v) m).mono fun v h => pos_of_pow_defined h hm
  have hE1 : ∀ᶠ v in 𝓝 t, 0 < e + f * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (e + f * v) (-(m + 1) - 1 - k)).mono fun v h =>
        pos_of_pow_defined h (fun j h => hm (-j - 2 - k) (by push_cast; linarith))
  have hC : ∀ᶠ v in 𝓝 t, c + d * v ≠ 0 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (c + d * v) k).mono fun v h => K.ne_zero _ _ h
  generalize eD : b * c + -(a * d) = D at *
  generalize eΔ : b * e + -(a * f) = Δ at *
  have d1 : (PowerExtension.realWithHeads E).powDefined D k := K.int_defined _ _ hD
  have d2 : (PowerExtension.realWithHeads E).powDefined Δ (k + 1) := by
    exact_mod_cast K.int_defined Δ (k + 1) hΔ
  have e1 : Δ ^ ((k : ℝ) + 1) = Δ ^ k * Δ := by rw [Real.rpow_add_one hΔ, Real.rpow_intCast]
  have d3 : Δ ^ ((k : ℝ) + 1) ≠ 0 := by rw [e1]; exact mul_ne_zero (zpow_ne_zero _ hΔ) hΔ
  have h : ∀ᶠ v in 𝓝 t, 0 < a + b * v ∧
      0 < e + f * v ∧
      0 < (e + f * v) ^ (m + 1) ∧
      (c * f + -(d * e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹) < 1 := by
    filter_upwards [hA, hE1] with v h1 h2
    refine ⟨h1, h2, Real.rpow_pos_of_pos h2 _, ?_⟩
    have h3 : 0 ≤ (d * e + -(c * f)) * D⁻¹ * ((a + b * v) * (e + f * v)⁻¹) := by positivity
    linarith
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (m + 1) (-(k : ℝ)) (m + 2) ((c * f + -(d *
      e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹))) := by
    filter_upwards [h] with v hv
    exact (hypergeometric2F1Domain_of_lt_one hb (by ring) hv.2.2.2).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hzt := ht.2.2.2
  casesm* _ ∧ _
  have dY : HasDerivAt (fun v => (a + b * v) ^ (m + 1) * ((e + f * v) ^ (m + 1))⁻¹) ((m + 1) * (Δ *
      ((a + b * t) ^ m * ((e + f * t) ^ (m + 1))⁻¹ * (e + f * t)⁻¹))) t := by
    refine ((hasDerivAt_rpow (m + 1) hasDerivAt_const_add_mul_real (by assumption)).fun_mul
      ((hasDerivAt_rpow (m + 1) hasDerivAt_const_add_mul_real (by assumption)).fun_inv (ne_of_gt (by
          assumption)))).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t))]
    generalize (a + b * t) ^ m = X, (e + f * t) ^ (m + 1) = Y at *
    generalize eA : a + b * t = A at *
    generalize eE : e + f * t = L at *
    field_simp
    subst eΔ eA eE; ring
  have dZ : HasDerivAt (fun v => (c * f + -(d * e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹)) ((c * f +
      -(d * e)) * D⁻¹ * (Δ / (e + f * t) ^ 2)) t := by
    refine ((hasDerivAt_const_add_mul_real.const_mul _).fun_mul ((hasDerivAt_const_add_mul_real.fun_inv (ne_of_gt (by
        assumption))).mul_const _)).congr_deriv ?_
    field_simp
    subst eΔ; ring
  have main := hasDerivAt_mul_hypergeometric2F1_comp_symm (p := (k : ℝ)) (c := m + 2) (t := t)
    (z := fun v => (c * f + -(d * e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹)) hb (by ring) hzt dY dZ
        (by
      rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t))]
      generalize (a + b * t) ^ m = X, (e + f * t) ^ (m + 1) = Y at *
      generalize eE : e + f * t = L at *
      field_simp)
  refine ((main.const_mul (D ^ k * ((Δ ^ k * Δ)⁻¹ * (m + 1)⁻¹))).congr_of_eventuallyEq (h.mono fun v
      hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [e1, Real.rpow_intCast]
    ring
  · have hCt := hC.self_of_nhds
    rw [show 1 - (c * f + -(d * e)) * (a + b * t) * ((e + f * t)⁻¹ * D⁻¹) =
      Δ * (c + d * t) * ((e + f * t)⁻¹ * D⁻¹) by
        generalize eE : e + f * t = L at *
        field_simp
        subst eD eΔ eE; ring,
      Real.rpow_sub (by assumption), Real.rpow_sub_one (ne_of_gt (by assumption)),
      Real.rpow_neg (le_of_lt (by assumption))]
    simp only [Real.rpow_intCast, mul_zpow, inv_zpow]
    have z1 := zpow_ne_zero k hD
    have z2 := zpow_ne_zero k hΔ
    have z3 := zpow_ne_zero k (ne_of_gt (by assumption : 0 < e + f * t))
    generalize D ^ k = X₁, Δ ^ k = X₂, (e + f * t) ^ k = X₃ at *
    field_simp

/-- RUBI release 1.1.1.3 #64 for `(d e - c f)/(b c - a d) ≥ 0`, over ℝ. -/
theorem rubi01_01_01_03Rule064ThreeLinearPowersClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule064ThreeLinearPowersClosedFormNondegenerate.heads rubi01_01_01_03Rule064ThreeLinearPowersClosedFormNondegenerate .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_03Rule064ThreeLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_01_01_03Rule064ThreeLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have hm : ∀ k : ℤ, m ≠ k := by assumption
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = k := by assumption
  have hD : b * c + -(a * d) ≠ 0 := by assumption
  have hΔ : b * e + -(a * f) ≠ 0 := by assumption
  have hs : 0 ≤ (d * e + -(c * f)) * (b * c + -(a * d))⁻¹ := by
    have h1 : 0 < (d * e + -(c * f)) * (b * c + -(a * d))⁻¹ ∨ d * e + -(c * f) = 0 ∨
      b * c + -(a * d) = 0 := by assumption
    rcases h1 with h | h | h
    · exact h.le
    · rw [h, zero_mul]
    · exact absurd h hD
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linarith)
  have hb : ¬IsNonpositiveInteger (m + 1) := not_isNonpositiveInteger_of_not_int fun k h => hm (k - 1) (by push_cast; linarith)
  obtain rfl : p = -(m + 1) - 1 - k := by linarith
  have hA : ∀ᶠ v in 𝓝 t, 0 < a + b * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (a + b * v) m).mono fun v h => pos_of_pow_defined h hm
  have hE1 : ∀ᶠ v in 𝓝 t, 0 < e + f * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (e + f * v) (-(m + 1) - 1 - k)).mono fun v h =>
        pos_of_pow_defined h (fun j h => hm (-j - 2 - k) (by push_cast; linarith))
  have hC : ∀ᶠ v in 𝓝 t, c + d * v ≠ 0 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (c + d * v) k).mono fun v h => K.ne_zero _ _ h
  generalize eD : b * c + -(a * d) = D at *
  generalize eΔ : b * e + -(a * f) = Δ at *
  have d1 : (PowerExtension.realWithHeads E).powDefined D k := K.int_defined _ _ hD
  have d2 : (PowerExtension.realWithHeads E).powDefined Δ (k + 1) := by
    exact_mod_cast K.int_defined Δ (k + 1) hΔ
  have e1 : Δ ^ ((k : ℝ) + 1) = Δ ^ k * Δ := by rw [Real.rpow_add_one hΔ, Real.rpow_intCast]
  have d3 : Δ ^ ((k : ℝ) + 1) ≠ 0 := by rw [e1]; exact mul_ne_zero (zpow_ne_zero _ hΔ) hΔ
  have h : ∀ᶠ v in 𝓝 t, 0 < a + b * v ∧
      0 < e + f * v ∧
      0 < (e + f * v) ^ (m + 1) ∧
      (c * f + -(d * e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹) < 1 := by
    filter_upwards [hA, hE1] with v h1 h2
    refine ⟨h1, h2, Real.rpow_pos_of_pos h2 _, ?_⟩
    have h3 : 0 ≤ (d * e + -(c * f)) * D⁻¹ * ((a + b * v) * (e + f * v)⁻¹) := by positivity
    linarith
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (m + 1) (-(k : ℝ)) (m + 2) ((c * f + -(d *
      e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹))) := by
    filter_upwards [h] with v hv
    exact (hypergeometric2F1Domain_of_lt_one hb (by ring) hv.2.2.2).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hzt := ht.2.2.2
  casesm* _ ∧ _
  have dY : HasDerivAt (fun v => (a + b * v) ^ (m + 1) * ((e + f * v) ^ (m + 1))⁻¹) ((m + 1) * (Δ *
      ((a + b * t) ^ m * ((e + f * t) ^ (m + 1))⁻¹ * (e + f * t)⁻¹))) t := by
    refine ((hasDerivAt_rpow (m + 1) hasDerivAt_const_add_mul_real (by assumption)).fun_mul
      ((hasDerivAt_rpow (m + 1) hasDerivAt_const_add_mul_real (by assumption)).fun_inv (ne_of_gt (by
          assumption)))).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t))]
    generalize (a + b * t) ^ m = X, (e + f * t) ^ (m + 1) = Y at *
    generalize eA : a + b * t = A at *
    generalize eE : e + f * t = L at *
    field_simp
    subst eΔ eA eE; ring
  have dZ : HasDerivAt (fun v => (c * f + -(d * e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹)) ((c * f +
      -(d * e)) * D⁻¹ * (Δ / (e + f * t) ^ 2)) t := by
    refine ((hasDerivAt_const_add_mul_real.const_mul _).fun_mul ((hasDerivAt_const_add_mul_real.fun_inv (ne_of_gt (by
        assumption))).mul_const _)).congr_deriv ?_
    field_simp
    subst eΔ; ring
  have main := hasDerivAt_mul_hypergeometric2F1_comp_symm (p := (k : ℝ)) (c := m + 2) (t := t)
    (z := fun v => (c * f + -(d * e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹)) hb (by ring) hzt dY dZ
        (by
      rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t))]
      generalize (a + b * t) ^ m = X, (e + f * t) ^ (m + 1) = Y at *
      generalize eE : e + f * t = L at *
      field_simp)
  refine ((main.const_mul (D ^ k * ((Δ ^ k * Δ)⁻¹ * (m + 1)⁻¹))).congr_of_eventuallyEq (h.mono fun v
      hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [e1, Real.rpow_intCast]
    ring
  · have hCt := hC.self_of_nhds
    rw [show 1 - (c * f + -(d * e)) * (a + b * t) * ((e + f * t)⁻¹ * D⁻¹) =
      Δ * (c + d * t) * ((e + f * t)⁻¹ * D⁻¹) by
        generalize eE : e + f * t = L at *
        field_simp
        subst eD eΔ eE; ring,
      Real.rpow_sub (by assumption), Real.rpow_sub_one (ne_of_gt (by assumption)),
      Real.rpow_neg (le_of_lt (by assumption))]
    simp only [Real.rpow_intCast, mul_zpow, inv_zpow]
    have z1 := zpow_ne_zero k hD
    have z2 := zpow_ne_zero k hΔ
    have z3 := zpow_ne_zero k (ne_of_gt (by assumption : 0 < e + f * t))
    generalize D ^ k = X₁, Δ ^ k = X₂, (e + f * t) ^ k = X₃ at *
    field_simp

/-- RUBI 1.1.1.3 #57 for `(b e - a f)/(b c - a d) > 0`, over ℝ. -/
theorem rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerate.heads rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerate .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd,
      K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have hm : ∀ k : ℤ, m ≠ k := by assumption
  have hn : ∀ k : ℤ, n ≠ k := by assumption
  have hp : ∀ k : ℤ, p ≠ k := by assumption
  have hκ : 0 < (b * e + -(a * f)) * (b * c + -(a * d))⁻¹ := by assumption
  have hD : b * c + -(a * d) ≠ 0 := fun h => by rw [h] at hκ; simp at hκ
  have hΔ : b * e + -(a * f) ≠ 0 := fun h => by rw [h] at hκ; simp at hκ
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linarith)
  have hb : ¬IsNonpositiveInteger (m + 1) := not_isNonpositiveInteger_of_not_int fun k h => hm (k - 1) (by push_cast; linarith)
  have hA : ∀ᶠ v in 𝓝 t, 0 < a + b * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (a + b * v) m).mono fun v h => pos_of_pow_defined h hm
  have hC : ∀ᶠ v in 𝓝 t, 0 < c + d * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (c + d * v) n).mono fun v h => pos_of_pow_defined h hn
  have hE1 : ∀ᶠ v in 𝓝 t, 0 < e + f * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (e + f * v) p).mono fun v h => pos_of_pow_defined h hp
  obtain rfl : p = -(m + n + 2) := by linarith
  generalize eD : b * c + -(a * d) = D at *
  generalize eΔ : b * e + -(a * f) = Δ at *
  have h : ∀ᶠ v in 𝓝 t, 0 < a + b * v ∧
      0 < c + d * v ∧
      0 < e + f * v ∧
      0 < Δ * (c + d * v) * ((e + f * v)⁻¹ * D⁻¹) ∧
      (c * f + -(d * e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹) = 1 - Δ * (c + d * v) * ((e + f *
          v)⁻¹ * D⁻¹) := by
    filter_upwards [hA, hC, hE1] with v h1 h2 h3
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · rw [show Δ * (c + d * v) * ((e + f * v)⁻¹ * D⁻¹) = Δ * D⁻¹ * ((c + d * v) * (e + f * v)⁻¹) by
          ring]
      positivity
    · field_simp
      subst eD eΔ; ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (m + 1) (-n) (m + 2) ((c * f + -(d * e)) *
      (a + b * v) * ((e + f * v)⁻¹ * D⁻¹))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.2.1
    have hv2 := hv.2.2.2.2
    exact (hypergeometric2F1Domain_of_lt_one hb (by ring) (by rw [hv2]; linarith)).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.2.1
  have hzt := ht.2.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => Δ * (c + d * v) * ((e + f * v)⁻¹ * D⁻¹)) (Δ * D⁻¹ * ((d * e + -(c *
      f)) / (e + f * t) ^ 2)) t := by
    refine ((hasDerivAt_const_add_mul_real.const_mul _).fun_mul ((hasDerivAt_const_add_mul_real.fun_inv (ne_of_gt (by
        assumption))).mul_const _)).congr_deriv ?_
    field_simp
    subst eD eΔ; ring
  have dY : HasDerivAt (fun v => (a + b * v) ^ (m + 1) * (c + d * v) ^ n * (e + f * v) ^ (-(m + n +
      2) + 1)) ((m + 1) * (Δ * ((a + b * t) ^ m * (c + d * t) ^ n * (e + f * t) ^ (-(m + n + 2)))) +
      n * ((Δ * D⁻¹ * ((d * e + -(c * f)) / (e + f * t) ^ 2)) / (Δ * (c + d * t) * ((e + f * t)⁻¹ *
      D⁻¹))) * ((a + b * t) ^ (m + 1) * (c + d * t) ^ n * (e + f * t) ^ (-(m + n + 2) + 1))) t := by
    refine (((hasDerivAt_rpow (m + 1) hasDerivAt_const_add_mul_real (by assumption)).fun_mul (hasDerivAt_rpow n
        hasDerivAt_const_add_mul_real (by assumption))).fun_mul
      (hasDerivAt_rpow (-(m + n + 2) + 1) hasDerivAt_const_add_mul_real (by assumption))).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t)), Real.rpow_add_one (ne_of_gt
        (by assumption : 0 < e + f * t))]
    generalize (a + b * t) ^ m = X, (c + d * t) ^ n = Y, (e + f * t) ^ (-(m + n + 2)) = Z
    generalize eA : a + b * t = A at *
    generalize eC : c + d * t = C at *
    generalize eE : e + f * t = L at *
    field_simp
    subst eD eΔ eA eC eE; ring
  have main := hasDerivAt_mul_base_power_mul_hypergeometric2F1_symm (p := n) (c := m + 2) (z := fun v => (c * f + -(d * e)) * (a + b *
      v) * ((e + f * v)⁻¹ * D⁻¹)) hb (by ring)
    (h.mono fun v hv => hv.2.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t)), Real.rpow_add_one (ne_of_gt
          (by assumption : 0 < e + f * t))]
      generalize (a + b * t) ^ m = X, (c + d * t) ^ n = Y, (e + f * t) ^ (-(m + n + 2)) = Z
      generalize eA : a + b * t = A at *
      generalize eC : c + d * t = C at *
      generalize eE : e + f * t = L at *
      field_simp
      subst eD eΔ eA eC eE; ring)
  refine ((main.const_mul ((m + 1)⁻¹ * Δ⁻¹)).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.2.1
    dsimp only
    rw [Real.rpow_neg hv1.le]
    ring
  · generalize eE : e + f * t = L at *
    field_simp

/-- RUBI release 1.1.1.3 #65 for `(b e - a f)/(b c - a d) > 0`, over ℝ. -/
theorem rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerate.heads rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerate .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have hm : ∀ k : ℤ, m ≠ k := by assumption
  have hn : ∀ k : ℤ, n ≠ k := by assumption
  have hp : ∀ k : ℤ, p ≠ k := by assumption
  have hκ : 0 < (b * e + -(a * f)) * (b * c + -(a * d))⁻¹ := by assumption
  have hD : b * c + -(a * d) ≠ 0 := fun h => by rw [h] at hκ; simp at hκ
  have hΔ : b * e + -(a * f) ≠ 0 := fun h => by rw [h] at hκ; simp at hκ
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linarith)
  have hb : ¬IsNonpositiveInteger (m + 1) := not_isNonpositiveInteger_of_not_int fun k h => hm (k - 1) (by push_cast; linarith)
  have hA : ∀ᶠ v in 𝓝 t, 0 < a + b * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (a + b * v) m).mono fun v h => pos_of_pow_defined h hm
  have hC : ∀ᶠ v in 𝓝 t, 0 < c + d * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (c + d * v) n).mono fun v h => pos_of_pow_defined h hn
  have hE1 : ∀ᶠ v in 𝓝 t, 0 < e + f * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (e + f * v) p).mono fun v h => pos_of_pow_defined h hp
  obtain rfl : p = -(m + n + 2) := by linarith
  generalize eD : b * c + -(a * d) = D at *
  generalize eΔ : b * e + -(a * f) = Δ at *
  have h : ∀ᶠ v in 𝓝 t, 0 < a + b * v ∧
      0 < c + d * v ∧
      0 < e + f * v ∧
      0 < Δ * (c + d * v) * ((e + f * v)⁻¹ * D⁻¹) ∧
      (c * f + -(d * e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹) = 1 - Δ * (c + d * v) * ((e + f *
          v)⁻¹ * D⁻¹) := by
    filter_upwards [hA, hC, hE1] with v h1 h2 h3
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · rw [show Δ * (c + d * v) * ((e + f * v)⁻¹ * D⁻¹) = Δ * D⁻¹ * ((c + d * v) * (e + f * v)⁻¹) by
          ring]
      positivity
    · field_simp
      subst eD eΔ; ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (m + 1) (-n) (m + 2) ((c * f + -(d * e)) *
      (a + b * v) * ((e + f * v)⁻¹ * D⁻¹))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.2.1
    have hv2 := hv.2.2.2.2
    exact (hypergeometric2F1Domain_of_lt_one hb (by ring) (by rw [hv2]; linarith)).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.2.1
  have hzt := ht.2.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => Δ * (c + d * v) * ((e + f * v)⁻¹ * D⁻¹)) (Δ * D⁻¹ * ((d * e + -(c *
      f)) / (e + f * t) ^ 2)) t := by
    refine ((hasDerivAt_const_add_mul_real.const_mul _).fun_mul ((hasDerivAt_const_add_mul_real.fun_inv (ne_of_gt (by
        assumption))).mul_const _)).congr_deriv ?_
    field_simp
    subst eD eΔ; ring
  have dY : HasDerivAt (fun v => (a + b * v) ^ (m + 1) * (c + d * v) ^ n * (e + f * v) ^ (-(m + n +
      2) + 1)) ((m + 1) * (Δ * ((a + b * t) ^ m * (c + d * t) ^ n * (e + f * t) ^ (-(m + n + 2)))) +
      n * ((Δ * D⁻¹ * ((d * e + -(c * f)) / (e + f * t) ^ 2)) / (Δ * (c + d * t) * ((e + f * t)⁻¹ *
      D⁻¹))) * ((a + b * t) ^ (m + 1) * (c + d * t) ^ n * (e + f * t) ^ (-(m + n + 2) + 1))) t := by
    refine (((hasDerivAt_rpow (m + 1) hasDerivAt_const_add_mul_real (by assumption)).fun_mul (hasDerivAt_rpow n
        hasDerivAt_const_add_mul_real (by assumption))).fun_mul
      (hasDerivAt_rpow (-(m + n + 2) + 1) hasDerivAt_const_add_mul_real (by assumption))).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t)), Real.rpow_add_one (ne_of_gt
        (by assumption : 0 < e + f * t))]
    generalize (a + b * t) ^ m = X, (c + d * t) ^ n = Y, (e + f * t) ^ (-(m + n + 2)) = Z
    generalize eA : a + b * t = A at *
    generalize eC : c + d * t = C at *
    generalize eE : e + f * t = L at *
    field_simp
    subst eD eΔ eA eC eE; ring
  have main := hasDerivAt_mul_base_power_mul_hypergeometric2F1_symm (p := n) (c := m + 2) (z := fun v => (c * f + -(d * e)) * (a + b *
      v) * ((e + f * v)⁻¹ * D⁻¹)) hb (by ring)
    (h.mono fun v hv => hv.2.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t)), Real.rpow_add_one (ne_of_gt
          (by assumption : 0 < e + f * t))]
      generalize (a + b * t) ^ m = X, (c + d * t) ^ n = Y, (e + f * t) ^ (-(m + n + 2)) = Z
      generalize eA : a + b * t = A at *
      generalize eC : c + d * t = C at *
      generalize eE : e + f * t = L at *
      field_simp
      subst eD eΔ eA eC eE; ring)
  refine ((main.const_mul ((m + 1)⁻¹ * Δ⁻¹)).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.2.1
    dsimp only
    rw [Real.rpow_neg hv1.le]
    ring
  · generalize eE : e + f * t = L at *
    field_simp

end

end OSR.Rubi
