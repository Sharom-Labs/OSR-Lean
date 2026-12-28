module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules064To065AndVersion4_16Rules056To057
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Real

@[expose] public noncomputable section

/-! # Three affine powers with a regular hypergeometric bottom parameter

The printed normalized formula only uses the slope coefficients through
the two determinants. The leading order may be a nonnegative integer.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The normalized primitive, without nonzero slope or leading nonintegrality tests. -/
def rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerateWithRegularBottom : CalculusRule := { rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerate with
  id := rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerate.id ++ "WithRegularBottom"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:65"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
    .nint (.var "n"),
    .or (.nint (.var "m")) (.ge (.var "m") (.int 0)),
    .nint (.var "p"),
    .gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))) (.int 0)] }

/-- The same hypergeometric head as in the original formula. -/
def rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerateWithRegularBottom.heads : List HeadSemantics := rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerate.heads

/-- The normalized primitive, without nonzero slope or leading nonintegrality tests. -/
def rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerateWithRegularBottom : CalculusRule := { rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerate with
  id := rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerate.id ++ "WithRegularBottom"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:57"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
    .nint (.var "n"),
    .or (.nint (.var "m")) (.ge (.var "m") (.int 0)),
    .nint (.var "p"),
    .gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))) (.int 0)] }

/-- The same hypergeometric head as in the original formula. -/
def rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerateWithRegularBottom.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerate.heads

theorem rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerateWithRegularBottom_holds_real :
    rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerateWithRegularBottom.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerateWithRegularBottom.heads .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerateWithRegularBottom.heads, rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerateWithRegularBottom, rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have hn : ∀ k : ℤ, n ≠ k := by assumption
  have hp : ∀ k : ℤ, p ≠ k := by assumption
  have hκ : 0 < (b * e + -(a * f)) * (b * c + -(a * d))⁻¹ := by assumption
  have hD : b * c + -(a * d) ≠ 0 := fun h => by rw [h] at hκ; simp at hκ
  have hΔ : b * e + -(a * f) ≠ 0 := fun h => by rw [h] at hκ; simp at hκ
  have hm : (∀ k : ℤ, m ≠ k) ∨ 0 < m ∨ m = 0 := by assumption
  have hb : ¬IsNonpositiveInteger (m + 1) := by
    refine not_isNonpositiveInteger_iff.mpr fun k h => ?_
    rcases hm with hn | hp
    · exact hn (-(k : ℤ) - 1) (by push_cast; linarith)
    · rcases hp with hp | hp <;> linarith [k.cast_nonneg (α := ℝ)]
  have hm1 : m + 1 ≠ 0 := by simpa using not_isNonpositiveInteger_iff.mp hb 0
  have hA : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (a + b * v) m := by assumption
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hA1 := hA.mono fun _ h => K.defined_add_one h
  have hC : ∀ᶠ v in 𝓝 t, 0 < c + d * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (c + d * v) n).mono fun v h => pos_of_pow_defined h hn
  have hE1 : ∀ᶠ v in 𝓝 t, 0 < e + f * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (e + f * v) p).mono fun v h => pos_of_pow_defined h hp
  obtain rfl : p = -(m + n + 2) := by linarith
  generalize eD : b * c + -(a * d) = D at *
  generalize eΔ : b * e + -(a * f) = Δ at *
  have h : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (a + b * v) (m + 1) ∧
      0 < c + d * v ∧
      0 < e + f * v ∧
      0 < Δ * (c + d * v) * ((e + f * v)⁻¹ * D⁻¹) ∧
      (c * f + -(d * e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹) = 1 - Δ * (c + d * v) * ((e + f *
          v)⁻¹ * D⁻¹) := by
    filter_upwards [hA1, hC, hE1] with v h1 h2 h3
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
  have dA := K.hasDerivAt_affine_pow_div hA1.self_of_nhds
  simp only [pow_realWithHeads] at dA
  have dY : HasDerivAt (fun v => (a + b * v) ^ (m + 1) * (c + d * v) ^ n * (e + f * v) ^ (-(m + n +
      2) + 1)) ((m + 1) * (Δ * ((a + b * t) ^ m * (c + d * t) ^ n * (e + f * t) ^ (-(m + n + 2)))) +
      n * ((Δ * D⁻¹ * ((d * e + -(c * f)) / (e + f * t) ^ 2)) / (Δ * (c + d * t) * ((e + f * t)⁻¹ *
      D⁻¹))) * ((a + b * t) ^ (m + 1) * (c + d * t) ^ n * (e + f * t) ^ (-(m + n + 2) + 1))) t := by
    refine ((dA.fun_mul (hasDerivAt_rpow n
        hasDerivAt_const_add_mul_real (by assumption))).fun_mul
      (hasDerivAt_rpow (-(m + n + 2) + 1) hasDerivAt_const_add_mul_real (by assumption))).congr_deriv ?_
    rw [Real.rpow_add_one hA0, Real.rpow_add_one (ne_of_gt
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
      rw [Real.rpow_add_one hA0, Real.rpow_add_one (ne_of_gt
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

theorem rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerateWithRegularBottom_holds_real :
    rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerateWithRegularBottom.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerateWithRegularBottom.heads .real :=
  rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerateWithRegularBottom_holds_real

theorem rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerateWithRegularBottom_instance_real :
    let env : String → ℝ := fun k =>
      if k = "m" ∨ k = "d" ∨ k = "f" then 0 else if k = "n" then -(1 / 2) else if k = "p" then -(3 / 2) else 1
    (∀ c ∈ rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerateWithRegularBottom.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerateWithRegularBottom.body := by
  norm_num [rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerateWithRegularBottom, rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_neg_one, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  constructor <;> intro k hk
  · have h : (2 : ℝ) * (k : ℝ) = -1 := by linarith
    have h' : (2 : ℤ) * k = -1 := by exact_mod_cast h
    omega
  · have h : (2 : ℝ) * (k : ℝ) = -3 := by linarith
    have h' : (2 : ℤ) * k = -3 := by exact_mod_cast h
    omega

theorem rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerateWithRegularBottom_instance_real :
    let env : String → ℝ := fun k =>
      if k = "m" ∨ k = "d" ∨ k = "f" then 0 else if k = "n" then -(1 / 2) else if k = "p" then -(3 / 2) else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerateWithRegularBottom.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerateWithRegularBottom.body := by
  norm_num [rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerateWithRegularBottom, rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_neg_one, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  constructor <;> intro k hk
  · have h : (2 : ℝ) * (k : ℝ) = -1 := by linarith
    have h' : (2 : ℤ) * k = -1 := by exact_mod_cast h
    omega
  · have h : (2 : ℝ) * (k : ℝ) = -3 := by linarith
    have h' : (2 : ℤ) * k = -3 := by exact_mod_cast h
    omega

end OSR.Rubi
