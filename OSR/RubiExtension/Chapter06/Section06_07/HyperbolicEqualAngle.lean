module

public import OSR.Heads.Hypergeometric2F1
import OSR.RubiExtension.Exponentials.EqualAngle
import OSR.RubiExtension.Exponentials.SumKernel

@[expose] public section
noncomputable section

namespace OSR.RubiExtension.Exponentials

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Equal written powers of the hyperbolic sine and cosine, with the doubled angle. -/
theorem hyperbolic_equal_angle_holds_real
    {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.hypergeometric2F1])
    {F a b c d e f g n s t : ℝ} (hF : 0 < F) (he : e ≠ 0) (hs : s = 1 ∨ s = -1) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let k := 2 * s
    let u := fun v => k * d + (k * e) * v
    let W := fun v => P.pow F (c * (a + b * v))
    let U := fun v => f * Real.sinh (d + e * v)
    let V := fun v => g * Real.cosh (d + e * v)
    let z := fun v => Real.exp (-2 * u v)
    let slope := -2 * (k * e)
    let β := (b * c * Real.log F + n * (k * e)) / slope
    let X := fun v => Real.exp (n * u v)
    ¬IsNonpositiveInteger β → P.powDefined (U t) n → P.powDefined (V t) n →
    P.powDefined (1 - z t) n → (z t < 1 ∨ IsNonpositiveInteger (-n)) →
    HasDerivAt (fun v =>
      (P.pow (U v) n * P.pow (V v) n / (X v * P.pow (1 - z v) n)) *
      (W v * X v / (β * slope) * realHypergeometric2F1 (-n) β (β + 1) (z v)))
      (W t * (P.pow (U t) n * P.pow (V t) n)) t := by
  dsimp only
  intro hβ hU hV hq hc
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have C := TrigAndExpLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp) hE
  have K := PowerDerivativeLaws.realWithHeads E
  have K₀ := PowerAlgebraLaws.real_with_heads E
  have hf : f ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hU)
  have hg : g ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hV)
  have hs₀ : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hk : (2 * s) ≠ 0 := mul_ne_zero (by norm_num) hs₀
  have hA : s * f * g / 4 ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hs₀ hf) hg) (by norm_num)
  have hAngle : HasDerivAt (fun v => d + e * v) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  have hW := real_weight_deriv (a := a) (b := b) (c := c) (t := t) hF
  have hU' := (((C.sinh (d + e * t)).comp t hAngle).const_mul f)
  have hV' := (((C.cosh (d + e * t)).comp t hAngle).const_mul g)
  have hm v : (f * Real.sinh (d + e * v)) * (g * Real.cosh (d + e * v)) =
      (s * f * g / 4) * (I.exp ((2 * s) * d + ((2 * s) * e) * v) - I.exp (-((2 * s) * d + ((2 * s) * e) * v))) := by
    rw [show (2 * s) * d + ((2 * s) * e) * v = (2 * s) * (d + e * v) by ring]
    exact hyperbolic_product_modes C hs f g _
  have hh := equal_orders_of_opposite_modes K K₀ C H hA (mul_ne_zero hk he) hβ
    (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (mul_ne_zero hk he))) hW hU' hV' hm hU hV hq hc
  simp only [Function.comp_apply, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads] at hh ⊢
  convert hh using 1
  funext v
  simp only [div_eq_mul_inv, mul_inv_rev]
  have hv := Real.exp_ne_zero (n * ((2 * s) * d + ((2 * s) * e) * v))
  field_simp [hv]

/-- Equal written powers of the hyperbolic sine and cosine, with the doubled angle. -/
theorem hyperbolic_equal_angle_holds_complex
    {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.hypergeometric2F1])
    {F a b c d e f g n s t : ℂ} (hF : F ≠ 0) (he : e ≠ 0) (hs : s = 1 ∨ s = -1) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let k := 2 * s
    let u := fun v => k * d + (k * e) * v
    let W := fun v => P.pow F (c * (a + b * v))
    let U := fun v => f * Complex.sinh (d + e * v)
    let V := fun v => g * Complex.cosh (d + e * v)
    let z := fun v => Complex.exp (-2 * u v)
    let slope := -2 * (k * e)
    let β := (b * c * Complex.log F + n * (k * e)) / slope
    let X := fun v => Complex.exp (n * u v)
    ¬IsNonpositiveInteger β → P.powDefined (U t) n → P.powDefined (V t) n →
    P.powDefined (1 - z t) n → (1 - z t ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-n)) →
    HasDerivAt (fun v =>
      (P.pow (U v) n * P.pow (V v) n / (X v * P.pow (1 - z v) n)) *
      (W v * X v / (β * slope) * hypergeometric2F1 (-n) β (β + 1) (z v)))
      (W t * (P.pow (U t) n * P.pow (V t) n)) t := by
  dsimp only
  intro hβ hU hV hq hc
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have C := TrigAndExpLaws.complexWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.complex (by simp) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  have K₀ := PowerAlgebraLaws.complex_with_heads E
  have hf : f ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hU)
  have hg : g ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hV)
  have hs₀ : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hk : (2 * s) ≠ 0 := mul_ne_zero (by norm_num) hs₀
  have hA : s * f * g / 4 ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hs₀ hf) hg) (by norm_num)
  have hAngle : HasDerivAt (fun v => d + e * v) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  have hW := complex_weight_deriv (a := a) (b := b) (c := c) (t := t) hF
  have hU' := (((C.sinh (d + e * t)).comp t hAngle).const_mul f)
  have hV' := (((C.cosh (d + e * t)).comp t hAngle).const_mul g)
  have hm v : (f * Complex.sinh (d + e * v)) * (g * Complex.cosh (d + e * v)) =
      (s * f * g / 4) * (I.exp ((2 * s) * d + ((2 * s) * e) * v) - I.exp (-((2 * s) * d + ((2 * s) * e) * v))) := by
    rw [show (2 * s) * d + ((2 * s) * e) * v = (2 * s) * (d + e * v) by ring]
    exact hyperbolic_product_modes C hs f g _
  have hh := equal_orders_of_opposite_modes K K₀ C H hA (mul_ne_zero hk he) hβ
    (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (mul_ne_zero hk he))) hW hU' hV' hm hU hV hq hc
  simp only [Function.comp_apply, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads] at hh ⊢
  convert hh using 1
  funext v
  simp only [div_eq_mul_inv, mul_inv_rev]
  have hv := Complex.exp_ne_zero (n * ((2 * s) * d + ((2 * s) * e) * v))
  field_simp [hv]

end OSR.RubiExtension.Exponentials
