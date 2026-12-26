module

public import OSR.Toolkit.Hypergeometric2F1
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! # Complex hypergeometric factors with a logarithmic derivative

For `F = ₂F₁(b, -p; b+1; z)`, the first-order identity only needs the cut of
`1-z` (or a terminating parameter). Normalization by `(1-z)^(-p)` cancels
that same principal power without splitting a product of complex powers.
-/

namespace OSR.Toolkit

variable {b p t R z' : ℂ} {y z : ℂ → ℂ}

/-- The hypergeometric derivative when `y' = bR` and `y z' = Rz`. In particular the
relation does not divide by `z`, which may vanish even identically. -/
theorem hasDerivAt_mul_hypergeometric2F1_complex (hb : ¬IsNonpositiveInteger b)
    (hcut : 1 - z t ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-p))
    (hy : HasDerivAt y (b * R) t) (hz : HasDerivAt z z' t) (e : y t * z' = R * z t) :
    HasDerivAt (fun x => y x * hypergeometric2F1 b (-p) (b + 1) (z x))
      (b * R * (1 - z t) ^ p) t := by
  simp only [hypergeometric2F1_symm _ (Or.inr rfl) (a := b) (b := -p)]
  obtain ⟨F', hF, h⟩ := hypergeometric2F1_deriv (a := -p) hb hcut
  refine (hy.fun_mul (hF.comp t hz)).congr_deriv ?_
  simp only [Function.comp, neg_neg] at h ⊢
  linear_combination F' * e + R * h

/-- Divide the prefactor by `(1-z)^p` before applying the differential identity. Only one
power is canceled, so no argument-sum restriction is needed to split it into factors. -/
theorem hasDerivAt_normalized_mul_hypergeometric2F1_complex (hb : ¬IsNonpositiveInteger b)
    (hcut : 1 - z t ∈ Complex.slitPlane) (hz : HasDerivAt z z' t)
    (hy : HasDerivAt y (b * R - p * (z' / (1 - z t)) * y t) t)
    (e : y t * z' = R * z t) :
    HasDerivAt (fun x => y x * (1 - z x) ^ (-p) * hypergeometric2F1 b (-p) (b + 1) (z x))
      (b * R) t := by
  let B := 1 - z t
  have hB : B ≠ 0 := Complex.slitPlane_ne_zero hcut
  have hP : B ^ p ≠ 0 := fun h => hB (((Complex.cpow_eq_zero_iff _ _).mp h).1)
  have dP := (hz.const_sub 1).cpow_const (c := -p) hcut
  have step : B ^ (-p - 1) = (B ^ p)⁻¹ / B := by
    rw [Complex.cpow_sub _ _ hB, Complex.cpow_neg, Complex.cpow_one]
  have dY : HasDerivAt (fun x => y x * (1 - z x) ^ (-p)) (b * (R * (B ^ p)⁻¹)) t := by
    refine (hy.fun_mul dP).congr_deriv ?_
    change (b * R - p * (z' / B) * y t) * B ^ (-p) + y t * (-p * B ^ (-p - 1) * -z') = _
    rw [step, Complex.cpow_neg]
    field_simp
    ring
  have rel : (y t * (1 - z t) ^ (-p)) * z' = (R * (B ^ p)⁻¹) * z t := by
    change (y t * B ^ (-p)) * z' = _
    rw [Complex.cpow_neg]
    linear_combination (B ^ p)⁻¹ * e
  refine (hasDerivAt_mul_hypergeometric2F1_complex hb (.inl hcut) dY hz rel).congr_deriv ?_
  change b * (R * (B ^ p)⁻¹) * B ^ p = b * R
  field_simp

/-- The cut `1-z ∉ slitPlane` for the three-affine-factor substitution pulls back to the
quotient of the second and third bases multiplied by the two determinants. -/
theorem one_sub_three_affine_hypergeometric_argument {a b c d e f x : ℂ}
    (hD : b * c - a * d ≠ 0) (hL : e + f * x ≠ 0) :
    1 - (c * f - d * e) * (a + b * x) / ((b * c - a * d) * (e + f * x)) =
      (b * e - a * f) * (c + d * x) / ((b * c - a * d) * (e + f * x)) := by
  have h := mul_ne_zero hD hL
  apply (eq_div_iff h).2
  rw [sub_mul, div_mul_cancel₀ _ h]
  ring

end OSR.Toolkit
