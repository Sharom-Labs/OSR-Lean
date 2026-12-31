module

public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.RubiExtension.Exponentials.SumKernel

@[expose] public section
noncomputable section

namespace OSR.RubiExtension.Exponentials

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The product of the two bases has two opposite modes. Their ratio is `-1`,
so the Gauss argument is just the doubled exponential coordinate. -/
theorem equal_orders_of_opposite_modes (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    (C : TrigAndExpLaws I) (H : Hypergeometric2F1DerivativeLaws I P G Off)
    {W U V : 𝕜 → 𝕜} {A d e n rate β t u' v' : 𝕜}
    (hA : A ≠ 0) (he : e ≠ 0) (hβ : ¬IsNonpositiveInteger β) (hr : β * (-2 * e) = rate + n * e)
    (hW : HasDerivAt W (rate * W t) t) (hU : HasDerivAt U u' t) (hV : HasDerivAt V v' t)
    (hUV : ∀ v, U v * V v = A * (I.exp (d + e * v) - I.exp (-(d + e * v))))
    (hUp : P.powDefined (U t) n) (hVp : P.powDefined (V t) n) :
    let z := fun v => I.exp (-2 * (d + e * v))
    P.powDefined (1 - z t) n → (Off (z t) ∨ IsNonpositiveInteger (-n)) →
    HasDerivAt (fun v => (W v * (P.pow (U v) n * P.pow (V v) n * (P.pow (1 - z v) n)⁻¹)) *
      (β * (-2 * e))⁻¹ * G (-n) β (β + 1) (z v)) (W t * (P.pow (U t) n * P.pow (V t) n)) t := by
  intro z hp hc
  have hUV' v : U v * V v = A * I.exp (d + e * v) + (-A) * I.exp (-(d + e * v)) := by rw [hUV]; ring
  simpa [z, sumArgument, hA] using
    equal_orders_of_two_modes K K₀ C H hA he hβ hr hW hU hV hUV' hUp hVp
      (by simpa [z, sumArgument, hA] using hp) (by simpa [z, sumArgument, hA] using hc)

/-- Doubled hyperbolic angle. The negative orientation exchanges the two modes. -/
theorem hyperbolic_product_modes [CharZero 𝕜] (C : TrigAndExpLaws I)
    {s : 𝕜} (hs : s = 1 ∨ s = -1) (f g u : 𝕜) :
    (f * I.fn .sinh u) * (g * I.fn .cosh u) =
      (s * f * g / 4) * (I.exp (2 * s * u) - I.exp (-(2 * s * u))) := by
  have H := (C.cosh_two_mul_and_sinh_two_mul (2 * u) u rfl).2
  rw [C.sinh_exp, ← C.exp_neg] at H
  rcases hs with rfl | rfl
  · simp only [mul_one]
    linear_combination -(f * g / 2) * H
  · have h₁ : (2 : 𝕜) * (-1) * u = -(2 * u) := by ring
    rw [h₁, neg_neg]
    linear_combination -(f * g / 2) * H

/-- Doubled trigonometric angle uses the imaginary unit only over `ℂ`. -/
theorem trig_product_modes {s : ℂ} (hs : s = 1 ∨ s = -1) (f g u : ℂ) :
    (f * Complex.sin u) * (g * Complex.cos u) =
      (-Complex.I * s * f * g / 4) * (Complex.exp (2 * s * Complex.I * u) - Complex.exp (-(2 * s * Complex.I * u))) := by
  have h := Complex.two_sin (2 * u)
  rw [Complex.sin_two_mul, show (2 * u) * Complex.I = 2 * Complex.I * u by ring,
    show -(2 * u) * Complex.I = -(2 * Complex.I * u) by ring] at h
  rcases hs with rfl | rfl
  · simp only [mul_one]
    linear_combination (f * g / 4) * h
  · rw [show 2 * (-1) * Complex.I * u = -(2 * Complex.I * u) by ring, neg_neg]
    linear_combination (f * g / 4) * h

end OSR.RubiExtension.Exponentials
