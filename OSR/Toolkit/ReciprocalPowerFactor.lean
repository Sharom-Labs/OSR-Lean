module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# The factor `d^k / x^k` of `(c + d / x)^k`

RUBI writes `(c + d / x)^k = d^k / x^k (1 + c x / d)^k`, and the same with `x^2` in place of `x`, to
take a constant out of an integral.  For an integer `k` this holds wherever the left side has a
value.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `(c + d / x)^k = d^k / x^k (1 + c x / d)^k` for an integer `k`. -/
theorem InterpretationLaws.pow_add_mul_inv_eq_mul (L : InterpretationLaws I P) {c d x : 𝕜} (k : ℤ) (hx : x ≠ 0) (hd : d ≠ 0)
    (h : c + d * x⁻¹ ≠ 0) :
    (P.powDefined x k ∧ P.pow x k ≠ 0) ∧ P.powDefined (1 + c * x * d⁻¹) k ∧ P.powDefined d k ∧
      P.pow d k * (P.pow x k)⁻¹ * P.pow (1 + c * x * d⁻¹) k = P.pow (c + d * x⁻¹) k := by
  have h1 : x * d⁻¹ * (d * x⁻¹) = 1 := by
    rw [show x * d⁻¹ * (d * x⁻¹) = x * x⁻¹ * (d * d⁻¹) by ring, mul_inv_cancel₀ hx,
      mul_inv_cancel₀ hd, mul_one]
  have h2 : 1 + c * x * d⁻¹ = x * d⁻¹ * (c + d * x⁻¹) := by linear_combination -h1
  have hxk := zpow_ne_zero k hx
  have hdk := zpow_ne_zero k hd
  have hf : 1 + c * x * d⁻¹ ≠ 0 := by
    rw [h2]
    exact mul_ne_zero (mul_ne_zero hx (inv_ne_zero hd)) h
  refine ⟨⟨L.pow.int_defined x k hx, by rwa [L.pow.pow_int]⟩, L.pow.int_defined _ k hf,
    L.pow.int_defined d k hd, ?_⟩
  rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, h2, mul_zpow, mul_zpow, inv_zpow]
  generalize (c + d * x⁻¹) ^ k = B
  generalize x ^ k = X at *
  generalize d ^ k = D at *
  linear_combination (B * (X * X⁻¹)) * mul_inv_cancel₀ hdk + B * mul_inv_cancel₀ hxk

/-- `(c + d / x^2)^k = d^k / x^(2 k) (1 + s x^2)^k` for an integer `k` and `c = s d`. -/
theorem InterpretationLaws.pow_add_mul_inv_sq_eq_mul (L : InterpretationLaws I P) {c d s x : 𝕜} (k : ℤ) (hc : c = s * d)
    (hx : x ^ 2 ≠ 0) (h : c + d * (x ^ 2)⁻¹ ≠ 0) :
    (P.powDefined x (2 * (k : 𝕜)) ∧ P.pow x (2 * (k : 𝕜)) ≠ 0) ∧ P.powDefined (1 + s * x ^ 2) k ∧
      P.powDefined d k ∧
        P.pow d k * (P.pow x (2 * (k : 𝕜)))⁻¹ * P.pow (1 + s * x ^ 2) k =
          P.pow (c + d * (x ^ 2)⁻¹) k := by
  have hd : d ≠ 0 := fun h0 => h (by rw [hc, h0]; ring)
  have hx0 : x ≠ 0 := fun h0 => hx (by rw [h0]; ring)
  have h1 : 1 + c * x ^ 2 * d⁻¹ = 1 + s * x ^ 2 := by
    rw [hc, show s * d * x ^ 2 * d⁻¹ = s * x ^ 2 * (d * d⁻¹) by ring, mul_inv_cancel₀ hd, mul_one]
  obtain ⟨⟨-, h2⟩, h3, h4, h5⟩ := pow_add_mul_inv_eq_mul L k hx hd h
  rw [h1] at h3 h5
  obtain ⟨q₁, q₂⟩ := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k : 𝕜)) (2 * k) hx0
    (by rw [Int.cast_mul, Int.cast_ofNat]) rfl
  have h6 : P.pow x (2 * (k : 𝕜)) = P.pow (x ^ 2) k := by
    rw [q₂, L.pow.pow_int, zpow_mul, zpow_ofNat]
  rw [h6]
  exact ⟨⟨q₁, h2⟩, h3, h4, h5⟩

end OSR.Toolkit
