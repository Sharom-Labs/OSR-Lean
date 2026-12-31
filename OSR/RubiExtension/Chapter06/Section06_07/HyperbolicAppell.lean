module

public import OSR.Heads.AppellF1
import OSR.RubiExtension.Exponentials.AppellKernel
import OSR.RubiExtension.Exponentials.SumKernel

@[expose] public section
noncomputable section

namespace OSR.RubiExtension.Exponentials

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Exponentially weighted written powers of sine and cosine in the two-root coordinate. -/
theorem hyperbolic_appell_holds_real
    {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.appellF1])
    {F a b c d e f g p q s t : ℝ} (hF : 0 < F) (he : e ≠ 0) (hs : s = 1 ∨ s = -1) :
    let P := PowerExtension.realWithHeads E
    let k := s
    let u := fun v => k * d + (k * e) * v
    let W := fun v => P.pow F (c * (a + b * v))
    let U := fun v => f * Real.sinh (d + e * v)
    let V := fun v => g * Real.cosh (d + e * v)
    let z := fun v => Real.exp (-2 * u v)
    let X := fun v => Real.exp ((p + q) * u v)
    let ρ := -2 * (k * e)
    let β := (b * c * Real.log F + (p + q) * (k * e)) / ρ
    ¬IsNonpositiveInteger β → P.powDefined (U t) p → P.powDefined (V t) q →
    P.powDefined (1 - z t) p → P.powDefined (1 + z t) q →
    (z t < 1 ∨ IsNonpositiveInteger (-p)) → (-z t < 1 ∨ IsNonpositiveInteger (-q)) →
    HasDerivAt (fun v => (P.pow (U v) p * P.pow (V v) q / (X v * P.pow (1 - z v) p * P.pow (1 + z v) q)) *
      (W v * X v / (β * ρ) * realAppellF1 β (-p) (-q) (z v) (-z v)))
      (W t * (P.pow (U t) p * P.pow (V t) q)) t := by
  intro P k u W U V z X ρ β hβ hU hV hp hq hc₁ hc₂
  let I := FieldInterpretation.real.withHeadInterpretation E
  have L := TrigAndExpLaws.realWithHeads E
  have H := AppellF1DerivativeLaws.real (by simp) hE
  have K := PowerDerivativeLaws.realWithHeads E
  have K₀ := PowerAlgebraLaws.real_with_heads E
  have hf : f ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hU)
  have hg : g ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hV)
  have hs₀ : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hk : k ≠ 0 := hs₀
  have hρ : ρ ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hk he)
  have hA : s * f / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hs₀ hf) (by norm_num)
  have hB : g / 2 ≠ 0 := div_ne_zero hg (by norm_num)
  have hS v : U v = (s * f / 2) * (I.exp (k * d + (k * e) * v) - I.exp (-(k * d + (k * e) * v))) := by
    rw [show k * d + (k * e) * v = k * (d + e * v) by ring]
    change f * I.fn .sinh (d + e * v) = _
    rw [L.sinh_exp, ← L.exp_neg]
    rcases hs with rfl | rfl <;> simp only [k, one_mul, neg_one_mul, neg_neg] <;> ring
  have hC v : V v = (g / 2) * (I.exp (k * d + (k * e) * v) + I.exp (-(k * d + (k * e) * v))) := by
    rw [show k * d + (k * e) * v = k * (d + e * v) by ring]
    change g * I.fn .cosh (d + e * v) = _
    rw [L.cosh_exp, ← L.exp_neg]
    rcases hs with rfl | rfl <;> simp only [k, one_mul, neg_one_mul, neg_neg] <;> ring
  have hW : HasDerivAt W ((b * c * Real.log F) * W t) t :=
    real_weight_deriv (a := a) (b := b) (c := c) (t := t) hF
  exact appell_opposite_roots K K₀ L H hA hB hρ hβ (div_mul_cancel₀ _ hρ) hW hS hC hU hV hp hq hc₁ hc₂

/-- Exponentially weighted written powers of sine and cosine in the two-root coordinate. -/
theorem hyperbolic_appell_holds_complex
    {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.appellF1])
    {F a b c d e f g p q s t : ℂ} (hF : F ≠ 0) (he : e ≠ 0) (hs : s = 1 ∨ s = -1) :
    let P := PowerExtension.complexWithHeads E
    let k := s
    let u := fun v => k * d + (k * e) * v
    let W := fun v => P.pow F (c * (a + b * v))
    let U := fun v => f * Complex.sinh (d + e * v)
    let V := fun v => g * Complex.cosh (d + e * v)
    let z := fun v => Complex.exp (-2 * u v)
    let X := fun v => Complex.exp ((p + q) * u v)
    let ρ := -2 * (k * e)
    let β := (b * c * Complex.log F + (p + q) * (k * e)) / ρ
    ¬IsNonpositiveInteger β → P.powDefined (U t) p → P.powDefined (V t) q →
    P.powDefined (1 - z t) p → P.powDefined (1 + z t) q →
    (1 - z t ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-p)) → (1 + z t ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-q)) →
    HasDerivAt (fun v => (P.pow (U v) p * P.pow (V v) q / (X v * P.pow (1 - z v) p * P.pow (1 + z v) q)) *
      (W v * X v / (β * ρ) * appellF1 β (-p) (-q) (z v) (-z v)))
      (W t * (P.pow (U t) p * P.pow (V t) q)) t := by
  intro P k u W U V z X ρ β hβ hU hV hp hq hc₁ hc₂
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := TrigAndExpLaws.complexWithHeads E
  have H := AppellF1DerivativeLaws.complex (by simp) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  have K₀ := PowerAlgebraLaws.complex_with_heads E
  have hf : f ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hU)
  have hg : g ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hV)
  have hs₀ : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hk : k ≠ 0 := hs₀
  have hρ : ρ ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hk he)
  have hA : s * f / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hs₀ hf) (by norm_num)
  have hB : g / 2 ≠ 0 := div_ne_zero hg (by norm_num)
  have hS v : U v = (s * f / 2) * (I.exp (k * d + (k * e) * v) - I.exp (-(k * d + (k * e) * v))) := by
    rw [show k * d + (k * e) * v = k * (d + e * v) by ring]
    change f * I.fn .sinh (d + e * v) = _
    rw [L.sinh_exp, ← L.exp_neg]
    rcases hs with rfl | rfl <;> simp only [k, one_mul, neg_one_mul, neg_neg] <;> ring
  have hC v : V v = (g / 2) * (I.exp (k * d + (k * e) * v) + I.exp (-(k * d + (k * e) * v))) := by
    rw [show k * d + (k * e) * v = k * (d + e * v) by ring]
    change g * I.fn .cosh (d + e * v) = _
    rw [L.cosh_exp, ← L.exp_neg]
    rcases hs with rfl | rfl <;> simp only [k, one_mul, neg_one_mul, neg_neg] <;> ring
  have hW : HasDerivAt W ((b * c * Complex.log F) * W t) t :=
    complex_weight_deriv (a := a) (b := b) (c := c) (t := t) hF
  exact appell_opposite_roots K K₀ L H hA hB hρ hβ (div_mul_cancel₀ _ hρ) hW hS hC hU hV hp hq hc₁ (by change (1 - -z t ∈ Complex.slitPlane) ∨ _; simpa only [sub_neg_eq_add] using hc₂)

end OSR.RubiExtension.Exponentials
