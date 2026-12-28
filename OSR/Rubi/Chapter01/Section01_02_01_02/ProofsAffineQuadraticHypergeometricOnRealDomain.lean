module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRule063AndVersion4_16Rules099To100
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Real

@[expose] public section
noncomputable section

/-! # Written real domains of the affine–quadratic hypergeometric primitives -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem hasDerivAt_rpow_of_ne_zero {f : ℝ → ℝ} {f' t : ℝ} (p : ℝ) (hf : HasDerivAt f f' t)
    (h0 : f t ≠ 0) : HasDerivAt (fun v => f v ^ p) (f' * p * (f t ^ p / f t)) t :=
  (hf.rpow_const (.inl h0)).congr_deriv (by rw [Real.rpow_sub_one h0])

/-- Keep the written radical, nonzero factors and the real hypergeometric argument domain. -/
def rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain : CalculusRule := { rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormNondegenerate with
  id := "integration.rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:63"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .nint (.var "p"),
    .or (.nint (.var "m")) (.gt (.var "m") (.int (-1))),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.int 4) (.app2 .mul (.var "a") (.var "c"))))) (.int 0),
    .gt (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.app2 .mul (.var "d") (.var "e"))))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

def rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain.heads : List HeadSemantics := rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormNondegenerate.heads

theorem rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain.heads rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain.heads, rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormNondegenerate.heads, rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain, rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  casesm* _ ∧ _
  have hn : (∀ k : ℤ, m ≠ k) ∨ -1 < m := by assumption
  have hp : ∀ k : ℤ, p ≠ k := by assumption
  have hab : 4 * (a * c) ≤ b ^ 2 := by rcases (by assumption : 4 * (a * c) < b ^ 2 ∨ b ^ 2 + -(4 * (a * c)) = 0) with h | h <;> linarith
  have hκ : 0 < c * d ^ 2 + -(b * (d * e)) + a * e ^ 2 := by assumption
  have c0 : c ≠ 0 := by assumption
  have hb : ¬IsNonpositiveInteger (m + 1) := by
    rcases hn with hn | hn
    · exact not_isNonpositiveInteger_of_not_int fun k h => hn (k - 1) (by push_cast; linarith)
    · exact not_isNonpositiveInteger_of_pos (by linarith)
  have hn1 : m + 1 ≠ 0 := fun h => hb ⟨0, by simpa using h⟩
  have hA : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (d + e * v) (m + 1) :=
    (by assumption : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (d + e * v) m).mono
      fun _ h => by simpa using K.defined_add_int 1 h
  have hAz : ∀ᶠ v in 𝓝 t, d + e * v ≠ 0 := hA.mono fun _ h => K.ne_zero _ _ h
  have hC : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (a + b * v + c * v ^ 2) p).mono fun v h => pos_of_pow_defined h
        hp
  obtain rfl : m = -(2 * p + 2) := by linarith
  have hq : √(b ^ 2 + -(4 * a * c)) ^ 2 = b ^ 2 + -(4 * a * c) := Real.sq_sqrt (by linarith)
  have hab' : 4 * a * c ≤ b ^ 2 := by linarith
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  have hK : (2 * c * d + -(b * e) + e * q) * (2 * c * d + -(b * e) + -(e * q)) =
      4 * c * (c * d ^ 2 + -(b * (d * e)) + a * e ^ 2) := by
    linear_combination (-e ^ 2) * hq
  have hK0 : (2 * c * d + -(b * e) + e * q) * (2 * c * d + -(b * e) + -(e * q)) ≠ 0 := by
    rw [hK]; exact mul_ne_zero (mul_ne_zero four_ne_zero c0) hκ.ne'
  have k1 := left_ne_zero_of_mul hK0
  have k2 := right_ne_zero_of_mul hK0
  have hQ : ∀ v : ℝ, a + b * v + c * v ^ 2 =
      (b + -q + 2 * c * v) * (b + q + 2 * c * v) / (4 * c) := fun v => by
    field_simp; linear_combination hq
  generalize e1 : 2 * c * d + -(b * e) + e * q = K₁ at *
  generalize e2 : 2 * c * d + -(b * e) + -(e * q) = K₂ at *
  have h : ∀ᶠ v in 𝓝 t, d + e * v ≠ 0 ∧
      0 < a + b * v + c * v ^ 2 ∧
      b + -q + 2 * c * v ≠ 0 ∧
      b + q + 2 * c * v ≠ 0 ∧
      0 < K₁ * (b + q + 2 * c * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹) ∧
      -(4 * c * q * (d + e * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹)) = 1 - K₁ * (b + q + 2 * c * v) *
          ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹) := by
    filter_upwards [hAz, hC] with v h1 h2
    have h3 : (b + -q + 2 * c * v) * (b + q + 2 * c * v) ≠ 0 := fun h => by
      rw [hQ, h, zero_div] at h2; exact lt_irrefl _ h2
    have h4 := left_ne_zero_of_mul h3
    have h5 := right_ne_zero_of_mul h3
    refine ⟨h1, h2, h4, h5, ?_, ?_⟩
    · rw [show K₁ * (b + q + 2 * c * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹) =
        (K₁ * K₂) * ((b + -q + 2 * c * v) * (b + q + 2 * c * v) / (4 * c)) * (4 * c) /
        (K₂ * (b + -q + 2 * c * v)) ^ 2 by field_simp, hK, ← hQ,
        show 4 * c * (c * d ^ 2 + -(b * (d * e)) + a * e ^ 2) * (a + b * v + c * v ^ 2) * (4 * c) =
          (4 * c) ^ 2 * ((c * d ^ 2 + -(b * (d * e)) + a * e ^ 2) * (a + b * v + c * v ^ 2)) by
              ring]
      positivity
    · generalize eL : b + -q + 2 * c * v = L at *
      field_simp
      subst e1 e2 eL; ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) ((-(2 * p + 2)) + 1) (-p) ((-(2 * p + 2))
      + 2) (-(4 * c * q * (d + e * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹)))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.2.2.1
    have hv2 := hv.2.2.2.2.2
    exact (hypergeometric2F1Domain_of_lt_one hb (by ring) (by rw [hv2]; linarith)).symm
  have h'' := hA.and (h.and h')
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.2.2.1
  have hzt := ht.2.2.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => K₁ * (b + q + 2 * c * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹)) (K₁ *
      K₂⁻¹ * (-(4 * c * q) / (b + -q + 2 * c * t) ^ 2)) t := by
    refine ((hasDerivAt_const_add_mul_real.const_mul _).fun_mul ((hasDerivAt_const_add_mul_real.fun_inv (by assumption)).mul_const
        _)).congr_deriv ?_
    field_simp
    ring
  have dY : HasDerivAt (fun v => (-(2 * c * v) + (q + -b)) * (d + e * v) ^ ((-(2 * p + 2)) + 1) * (a
      + b * v + c * v ^ 2) ^ p) (((-(2 * p + 2)) + 1) * (K₁ * ((d + e * t) ^ (-(2 * p + 2)) * (a + b
      * t + c * t ^ 2) ^ p)) + p * ((K₁ * K₂⁻¹ * (-(4 * c * q) / (b + -q + 2 * c * t) ^ 2)) / (K₁ *
      (b + q + 2 * c * t) * ((b + -q + 2 * c * t)⁻¹ * K₂⁻¹))) * ((-(2 * c * t) + (q + -b)) * (d + e
      * t) ^ ((-(2 * p + 2)) + 1) * (a + b * t + c * t ^ 2) ^ p)) t := by
    refine (((((hasDerivAt_id' t).const_mul (2 * c)).fun_neg.add_const (q + -b)).fun_mul
        (hasDerivAt_rpow_of_ne_zero ((-(2 * p + 2)) + 1) hasDerivAt_const_add_mul_real (by assumption))).fun_mul
      (hasDerivAt_rpow p hasDerivAt_quadratic_real (by assumption))).congr_deriv ?_
    rw [Real.rpow_add_one (by assumption : d + e * t ≠ 0)]
    generalize (d + e * t) ^ (-(2 * p + 2)) = X, (a + b * t + c * t ^ 2) ^ p = Y
    rw [hQ t]
    generalize eA : d + e * t = A at *
    generalize eN : (-(2 * p + 2)) + 1 = N at *
    generalize eL : b + -q + 2 * c * t = L at *
    generalize eM : b + q + 2 * c * t = M at *
    field_simp
    subst e1 e2 eA eN eL eM; ring
  have main := hasDerivAt_mul_base_power_mul_hypergeometric2F1_symm (p := p) (c := (-(2 * p + 2)) + 2) (z := fun v => -(4 * c * q * (d +
      e * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹))) hb (by ring)
    (h.mono fun v hv => hv.2.2.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (by assumption : d + e * t ≠ 0)]
      generalize (d + e * t) ^ (-(2 * p + 2)) = X, (a + b * t + c * t ^ 2) ^ p = Y
      generalize eA : d + e * t = A at *
      generalize eN : (-(2 * p + 2)) + 1 = N at *
      generalize eL : b + -q + 2 * c * t = L at *
      generalize eM : b + q + 2 * c * t = M at *
      field_simp
      subst e1 e2 eA eN eL eM; ring)
  refine ((main.const_mul (K₁⁻¹ * ((-(2 * p + 2)) + 1)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.2.2.1
    dsimp only
    ring
  · generalize (-(2 * p + 2)) + 1 = N at *
    field_simp

/-- Keep the written radical, nonzero factors and the real hypergeometric argument domain. -/
def rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain : CalculusRule := { rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormNondegenerate with
  id := "integration.rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:99"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .nint (.var "p"),
    .or (.nint (.var "m")) (.gt (.var "m") (.int (-1))),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.int 4) (.app2 .mul (.var "a") (.var "c"))))) (.int 0),
    .gt (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.app2 .mul (.var "d") (.var "e"))))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

def rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain.heads : List HeadSemantics := rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormNondegenerate.heads

theorem rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain.heads rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain .real :=
  rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormOnRealHypergeometricDomain_holds_real

/-- Keep the written radical, nonzero factors and the real hypergeometric argument domain. -/
def rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormOnRealHypergeometricDomain : CalculusRule := { rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate with
  id := "integration.rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormOnRealHypergeometricDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:100"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .nint (.var "p"),
    .or (.nint (.var "m")) (.gt (.var "m") (.int (-1))),
    .ne (.var "c") (.int 0),
    .ge (.int 0) (.app2 .mul (.var "a") (.var "c")),
    .gt (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

def rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormOnRealHypergeometricDomain.heads : List HeadSemantics := rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.heads

theorem rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormOnRealHypergeometricDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormOnRealHypergeometricDomain.heads rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormOnRealHypergeometricDomain .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormOnRealHypergeometricDomain.heads, rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.heads, rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormOnRealHypergeometricDomain, rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd,
      K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  have hn : (∀ k : ℤ, m ≠ k) ∨ -1 < m := by assumption
  have hp : ∀ k : ℤ, p ≠ k := by assumption
  have hab : a * c ≤ 0 := by rcases (by assumption : a * c < 0 ∨ a = 0 ∨ c = 0) with h | rfl | rfl <;> first | exact h.le | simp
  have hκ : 0 < c * d ^ 2 + a * e ^ 2 := by assumption
  have b0 : c ≠ 0 := by assumption
  have hb : ¬IsNonpositiveInteger (m + 1) := by
    rcases hn with hn | hn
    · exact not_isNonpositiveInteger_of_not_int fun k h => hn (k - 1) (by push_cast; linarith)
    · exact not_isNonpositiveInteger_of_pos (by linarith)
  have hn1 : m + 1 ≠ 0 := fun h => hb ⟨0, by simpa using h⟩
  have hA : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (d + e * v) (m + 1) :=
    (by assumption : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (d + e * v) m).mono
      fun _ h => by simpa using K.defined_add_int 1 h
  have hAz : ∀ᶠ v in 𝓝 t, d + e * v ≠ 0 := hA.mono fun _ h => K.ne_zero _ _ h
  have hC : ∀ᶠ v in 𝓝 t, 0 < a + c * v ^ 2 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (a + c * v ^ 2) p).mono fun v h => pos_of_pow_defined h hp
  obtain rfl : m = -(2 * p + 2) := by linarith
  have hq : √(-(a * c)) ^ 2 = -(a * c) := Real.sq_sqrt (by linarith)
  have hab' : a * c ≤ 0 := hab
  generalize √(-(a * c)) = q at *
  have hK : (c * d + e * q) * (c * d + -(e * q)) = c * (c * d ^ 2 + a * e ^ 2) := by
    linear_combination (-e ^ 2) * hq
  have hK0 : (c * d + e * q) * (c * d + -(e * q)) ≠ 0 := by
    rw [hK]; exact mul_ne_zero b0 hκ.ne'
  have k1 := left_ne_zero_of_mul hK0
  have k2 := right_ne_zero_of_mul hK0
  have hQ : ∀ v : ℝ, a + c * v ^ 2 = (-q + c * v) * (q + c * v) / c := fun v => by
    field_simp; linear_combination hq
  generalize e1 : c * d + e * q = K₁ at *
  generalize e2 : c * d + -(e * q) = K₂ at *
  have h : ∀ᶠ v in 𝓝 t, d + e * v ≠ 0 ∧
      0 < a + c * v ^ 2 ∧
      -q + c * v ≠ 0 ∧
      q + c * v ≠ 0 ∧
      q + -(c * v) ≠ 0 ∧
      0 < K₁ * (q + c * v) * ((-q + c * v)⁻¹ * K₂⁻¹) ∧
      2 * c * q * (d + e * v) * ((q + -(c * v))⁻¹ * K₂⁻¹) = 1 - K₁ * (q + c * v) * ((-q + c * v)⁻¹ *
          K₂⁻¹) := by
    filter_upwards [hAz, hC] with v h1 h2
    have h3 : (-q + c * v) * (q + c * v) ≠ 0 := fun h => by
      rw [hQ, h, zero_div] at h2; exact lt_irrefl _ h2
    have h4 := left_ne_zero_of_mul h3
    have h5 := right_ne_zero_of_mul h3
    have h6 : q + -(c * v) ≠ 0 := fun h => h4 (by linarith)
    refine ⟨h1, h2, h4, h5, h6, ?_, ?_⟩
    · rw [show K₁ * (q + c * v) * ((-q + c * v)⁻¹ * K₂⁻¹) = (K₁ * K₂) * ((-q + c * v) * (q + c * v)
          / c) * c /
        (K₂ * (-q + c * v)) ^ 2 by field_simp, hK, ← hQ,
        show c * (c * d ^ 2 + a * e ^ 2) * (a + c * v ^ 2) * c =
          c ^ 2 * ((c * d ^ 2 + a * e ^ 2) * (a + c * v ^ 2)) by ring]
      positivity
    · field_simp
      subst e1 e2; ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) ((-(2 * p + 2)) + 1) (-p) ((-(2 * p + 2))
      + 2) (2 * c * q * (d + e * v) * ((q + -(c * v))⁻¹ * K₂⁻¹))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.2.2.2.1
    have hv2 := hv.2.2.2.2.2.2
    exact (hypergeometric2F1Domain_of_lt_one hb (by ring) (by rw [hv2]; linarith)).symm
  have h'' := hA.and (h.and h')
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.2.2.2.1
  have hzt := ht.2.2.2.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => K₁ * (q + c * v) * ((-q + c * v)⁻¹ * K₂⁻¹)) (K₁ * K₂⁻¹ * (-(2 * c *
      q) / (-q + c * t) ^ 2)) t := by
    refine ((hasDerivAt_const_add_mul_real.const_mul _).fun_mul ((hasDerivAt_const_add_mul_real.fun_inv (by assumption)).mul_const
        _)).congr_deriv ?_
    field_simp
    subst e1 e2; ring
  have dY : HasDerivAt (fun v => (q + -(c * v)) * (d + e * v) ^ ((-(2 * p + 2)) + 1) * (a + c * v ^
      2) ^ p) (((-(2 * p + 2)) + 1) * (K₁ * ((d + e * t) ^ (-(2 * p + 2)) * (a + c * t ^ 2) ^ p)) +
      p * ((K₁ * K₂⁻¹ * (-(2 * c * q) / (-q + c * t) ^ 2)) / (K₁ * (q + c * t) * ((-q + c * t)⁻¹ *
      K₂⁻¹))) * ((q + -(c * t)) * (d + e * t) ^ ((-(2 * p + 2)) + 1) * (a + c * t ^ 2) ^ p)) t := by
    refine (((((hasDerivAt_id' t).const_mul c).fun_neg.const_add q).fun_mul (hasDerivAt_rpow_of_ne_zero ((-(2 *
        p + 2)) + 1) hasDerivAt_const_add_mul_real (by assumption))).fun_mul
      (hasDerivAt_rpow p hasDerivAt_const_add_mul_sq_real (by assumption))).congr_deriv ?_
    rw [Real.rpow_add_one (by assumption : d + e * t ≠ 0)]
    generalize (d + e * t) ^ (-(2 * p + 2)) = X, (a + c * t ^ 2) ^ p = Y
    rw [hQ t]
    generalize eA : d + e * t = A at *
    generalize eN : (-(2 * p + 2)) + 1 = N at *
    generalize eL : -q + c * t = L at *
    generalize eM : q + c * t = M at *
    generalize eO : q + -(c * t) = O at *
    field_simp
    subst e1 e2 eA eN eL eM eO; ring
  have main := hasDerivAt_mul_base_power_mul_hypergeometric2F1_symm (p := p) (c := (-(2 * p + 2)) + 2) (z := fun v => 2 * c * q * (d + e
      * v) * ((q + -(c * v))⁻¹ * K₂⁻¹)) hb (by ring)
    (h.mono fun v hv => hv.2.2.2.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (by assumption : d + e * t ≠ 0)]
      generalize (d + e * t) ^ (-(2 * p + 2)) = X, (a + c * t ^ 2) ^ p = Y
      generalize eA : d + e * t = A at *
      generalize eN : (-(2 * p + 2)) + 1 = N at *
      generalize eL : -q + c * t = L at *
      generalize eM : q + c * t = M at *
      generalize eO : q + -(c * t) = O at *
      field_simp
      subst e1 e2 eA eN eL eM eO; ring)
  refine ((main.const_mul (K₁⁻¹ * ((-(2 * p + 2)) + 1)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.2.2.2.1
    dsimp only
    ring
  · generalize (-(2 * p + 2)) + 1 = N at *
    field_simp

end OSR.Rubi
