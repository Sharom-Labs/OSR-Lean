module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRule039
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Real

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md)

`∫ (c + d x)^n (a + b x^2)^p dx` for `n + 2 p + 2 = 0`, over ℝ: `a + b x^2` has the linear factors
`q + b x` and `q - b x` with `q^2 = -a b`, and `1 - z` is a multiple of their quotient. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- Allow positive integral affine order, preserving the written real Gauss formula. -/
def rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithRegularAffineOrder : CalculusRule := { rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate with
  id := rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.id ++ "WithRegularAffineOrder"
  legacyId := rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.legacyId
  conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .or (.nint (.var "n")) (.gt (.var "n") (.int 0)),
    .nint (.var "p"),
    .gt (.int 0) (.app2 .mul (.var "a") (.var "b")),
    .gt (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)] }

noncomputable def rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithRegularAffineOrder.heads := rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.heads

theorem rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithRegularAffineOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithRegularAffineOrder.heads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithRegularAffineOrder .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithRegularAffineOrder.heads, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.heads, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithRegularAffineOrder, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have hn : (∀ k : ℤ, n ≠ k) ∨ 0 < n := by assumption
  have hp : ∀ k : ℤ, p ≠ k := by assumption
  have hab : a * b < 0 := by assumption
  have hκ : 0 < b * c ^ 2 + a * d ^ 2 := by assumption
  have b0 : b ≠ 0 := fun h => by rw [h] at hab; simp at hab
  have hb : ¬IsNonpositiveInteger (n + 1) := by
    rcases hn with hn | hn
    · exact not_isNonpositiveInteger_of_not_int fun k h => hn (k - 1) (by push_cast; linarith)
    · exact not_isNonpositiveInteger_of_pos (by linarith)
  have hn1 : n + 1 ≠ 0 := fun h => by
    rcases hn with hn | hn
    · exact hn (-1) (by push_cast; linarith)
    · linarith
  have hAn : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (c + d * v) n := by assumption
  have hA : ∀ᶠ v in 𝓝 t, (c + d * v) ≠ 0 := hAn.mono fun _ h => K.ne_zero _ _ h
  have hAp := hAn.mono fun _ h => K.defined_add_one h
  have hC : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (a + b * v ^ 2) p).mono fun v h => pos_of_pow_defined h hp
  obtain rfl : n = -(2 * p + 2) := by linarith
  have hq0 : 0 < √(-(a * b)) := Real.sqrt_pos.2 (by linarith)
  have hq : √(-(a * b)) ^ 2 = -(a * b) := Real.sq_sqrt (by linarith)
  have hab' : a * b ≤ 0 := hab.le
  generalize √(-(a * b)) = q at *
  have hK : (b * c + d * q) * (b * c + -(d * q)) = b * (b * c ^ 2 + a * d ^ 2) := by
    linear_combination (-d ^ 2) * hq
  have hK0 : (b * c + d * q) * (b * c + -(d * q)) ≠ 0 := by
    rw [hK]; exact mul_ne_zero b0 hκ.ne'
  have k1 := left_ne_zero_of_mul hK0
  have k2 := right_ne_zero_of_mul hK0
  have hQ : ∀ v : ℝ, a + b * v ^ 2 = (-q + b * v) * (q + b * v) / b := fun v => by
    field_simp; linear_combination hq
  generalize e1 : b * c + d * q = K₁ at *
  generalize e2 : b * c + -(d * q) = K₂ at *
  have h : ∀ᶠ v in 𝓝 t, c + d * v ≠ 0 ∧
      0 < a + b * v ^ 2 ∧
      -q + b * v ≠ 0 ∧
      q + b * v ≠ 0 ∧
      q + -(b * v) ≠ 0 ∧
      0 < K₁ * (q + b * v) * ((-q + b * v)⁻¹ * K₂⁻¹) ∧
      2 * b * q * (c + d * v) * ((q + -(b * v))⁻¹ * K₂⁻¹) = 1 - K₁ * (q + b * v) * ((-q + b * v)⁻¹ *
          K₂⁻¹) := by
    filter_upwards [hA, hC] with v h1 h2
    have h3 : (-q + b * v) * (q + b * v) ≠ 0 := fun h => by
      rw [hQ, h, zero_div] at h2; exact lt_irrefl _ h2
    have h4 := left_ne_zero_of_mul h3
    have h5 := right_ne_zero_of_mul h3
    have h6 : q + -(b * v) ≠ 0 := fun h => h4 (by linarith)
    refine ⟨h1, h2, h4, h5, h6, ?_, ?_⟩
    · rw [show K₁ * (q + b * v) * ((-q + b * v)⁻¹ * K₂⁻¹) = (K₁ * K₂) * ((-q + b * v) * (q + b * v)
          / b) * b /
        (K₂ * (-q + b * v)) ^ 2 by field_simp, hK, ← hQ,
        show b * (b * c ^ 2 + a * d ^ 2) * (a + b * v ^ 2) * b =
          b ^ 2 * ((b * c ^ 2 + a * d ^ 2) * (a + b * v ^ 2)) by ring]
      positivity
    · field_simp
      subst e1 e2; ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) ((-(2 * p + 2)) + 1) (-p) ((-(2 * p + 2))
      + 2) (2 * b * q * (c + d * v) * ((q + -(b * v))⁻¹ * K₂⁻¹))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.2.2.2.1
    have hv2 := hv.2.2.2.2.2.2
    exact (hypergeometric2F1Domain_of_lt_one hb (by ring) (by rw [hv2]; linarith)).symm
  have h'' := h.and (h'.and hAp)
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.2.2.2.1
  have hzt := ht.2.2.2.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => K₁ * (q + b * v) * ((-q + b * v)⁻¹ * K₂⁻¹)) (K₁ * K₂⁻¹ * (-(2 * b *
      q) / (-q + b * t) ^ 2)) t := by
    refine ((hasDerivAt_const_add_mul_real.const_mul _).fun_mul ((hasDerivAt_const_add_mul_real.fun_inv (by assumption)).mul_const
        _)).congr_deriv ?_
    field_simp
    subst e1 e2; ring
  have dY : HasDerivAt (fun v => (q + -(b * v)) * (c + d * v) ^ ((-(2 * p + 2)) + 1) * (a + b * v ^
      2) ^ p) (((-(2 * p + 2)) + 1) * (K₁ * ((c + d * t) ^ (-(2 * p + 2)) * (a + b * t ^ 2) ^ p)) +
      p * ((K₁ * K₂⁻¹ * (-(2 * b * q) / (-q + b * t) ^ 2)) / (K₁ * (q + b * t) * ((-q + b * t)⁻¹ *
      K₂⁻¹))) * ((q + -(b * t)) * (c + d * t) ^ ((-(2 * p + 2)) + 1) * (a + b * t ^ 2) ^ p)) t := by
    refine (((((hasDerivAt_id' t).const_mul b).fun_neg.const_add q).fun_mul (K.hasDerivAt_comp_div hAp.self_of_nhds hasDerivAt_const_add_mul_real)).fun_mul
      (hasDerivAt_rpow p hasDerivAt_const_add_mul_sq_real (by assumption))).congr_deriv ?_
    simp only [pow_realWithHeads]
    rw [Real.rpow_add_one (by assumption : c + d * t ≠ 0)]
    generalize (c + d * t) ^ (-(2 * p + 2)) = X, (a + b * t ^ 2) ^ p = Y
    rw [hQ t]
    generalize eA : c + d * t = A at *
    generalize eN : (-(2 * p + 2)) + 1 = N at *
    generalize eL : -q + b * t = L at *
    generalize eM : q + b * t = M at *
    generalize eO : q + -(b * t) = O at *
    field_simp
    subst e1 e2 eA eN eL eM eO; ring
  have main := hasDerivAt_mul_base_power_mul_hypergeometric2F1_symm (p := p) (c := (-(2 * p + 2)) + 2) (z := fun v => 2 * b * q * (c + d
      * v) * ((q + -(b * v))⁻¹ * K₂⁻¹)) hb (by ring)
    (h.mono fun v hv => hv.2.2.2.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (by assumption : c + d * t ≠ 0)]
      generalize (c + d * t) ^ (-(2 * p + 2)) = X, (a + b * t ^ 2) ^ p = Y
      generalize eA : c + d * t = A at *
      generalize eN : (-(2 * p + 2)) + 1 = N at *
      generalize eL : -q + b * t = L at *
      generalize eM : q + b * t = M at *
      generalize eO : q + -(b * t) = O at *
      field_simp
      subst e1 e2 eA eN eL eM eO; ring)
  refine ((main.const_mul (K₁⁻¹ * ((-(2 * p + 2)) + 1)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.2.2.2.1
    dsimp only
    ring
  · generalize (-(2 * p + 2)) + 1 = N at *
    field_simp

/-- The affine base varies and the affine order is the positive integer 1. -/
theorem rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithRegularAffineOrder_instance_real :
    let env : String → ℝ := fun k => if k = "a" then 4 else if k = "b" then -1 else if k = "c" then 2 else if k = "d" then -2 else if k = "p" then -(3/2) else 1
    (∀ c ∈ rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithRegularAffineOrder.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" (1/2)) rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithRegularAffineOrder.body := by
  norm_num [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithRegularAffineOrder, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]
  intro j hj
  have h : (-3 : ℝ) = ((2 * j : ℤ) : ℝ) := by push_cast; linarith
  have hj' : (-3 : ℤ) = 2 * j := by exact_mod_cast h
  omega

end

end OSR.Rubi
