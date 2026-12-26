module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.Toolkit.CubeRootQuotient

@[expose] public section

namespace OSR.Toolkit

/-- When the coefficient relation holds, the scaled cube root lies on the Fermat cubic
`R³ = (B - z)³ + z³`; the resulting ratio reduces the antiderivative to `1/(1-y³)`. -/
theorem quadratic_cube_root_linear_fraction {a b c d e t : ℝ}
    (hc : c ≠ 0) (he : e ≠ 0) (hB : 2 * c * d - b * e ≠ 0)
    (hcoef : c ^ 2 * d ^ 2 - b * c * d * e + b ^ 2 * e ^ 2 - 3 * a * c * e ^ 2 = 0)
    (hq : 0 < a + b * t + c * t ^ 2) (hl : d + e * t ≠ 0) :
    let B := 2 * c * d - b * e
    let K₀ := 3 * c * e ^ 2 * B
    let K := K₀ * ((K₀ ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹
    let S (x : ℝ) := (a + b * x + c * x ^ 2) ^ (1 * 3⁻¹ : ℝ)
    let Y (x : ℝ) := (B - c * (d + e * x)) * (K * S x)⁻¹
    K ≠ 0 ∧ K * S t ≠ 0 ∧ 1 - Y t ^ 3 ≠ 0 ∧
      ∃ dy, HasDerivAt Y dy t ∧ dy / (1 - Y t ^ 3) = -(K ^ 2 / (3 * c * e)) / ((d + e * t) * S t) := by
  dsimp only
  let B := 2 * c * d - b * e
  let K₀ := 3 * c * e ^ 2 * B
  let K := K₀ * ((K₀ ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹
  let Q (x : ℝ) := a + b * x + c * x ^ 2
  let S (x : ℝ) := Q x ^ (1 * 3⁻¹ : ℝ)
  let z (x : ℝ) := c * (d + e * x)
  let N (x : ℝ) := B - z x
  let R (x : ℝ) := K * S x
  have hK₀ : K₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero 2 he)) hB
  obtain ⟨hk3, _, _, hkpos, _⟩ := rpow_thirds (sq_pos_of_ne_zero hK₀)
  have hk : K ≠ 0 := mul_ne_zero hK₀ (inv_ne_zero hkpos.ne')
  have hK3 : K ^ 3 = K₀ := by
    dsimp only [K]
    rw [mul_pow, inv_pow, hk3]
    field_simp
  obtain ⟨hs3, _, _, hspos, _⟩ := rpow_thirds hq
  have hs : S t ≠ 0 := hspos.ne'
  have hr : R t ≠ 0 := mul_ne_zero hk hs
  have hz : z t ≠ 0 := mul_ne_zero hc hl
  have hsQ : S t ^ 3 = Q t := hs3
  have hBz (x : ℝ) : N x + z x = B := by dsimp [N]; ring
  have hf : R t ^ 3 = N t ^ 3 + z t ^ 3 := by
    change (K * S t) ^ 3 = _
    rw [mul_pow, hK3, hsQ]
    dsimp [K₀, B, Q, N, z]
    linear_combination -(2 * c * d - b * e) * hcoef
  have dz : HasDerivAt z (c * e) t := by
    convert (((hasDerivAt_id' t).const_mul e).const_add d).const_mul c using 1; simp
  have dn : HasDerivAt N (-(c * e)) t := dz.const_sub B
  have dq : HasDerivAt Q (b + 2 * c * t) t := by
    convert ((((hasDerivAt_id' t).const_mul b).const_add a).add
      (((hasDerivAt_id' t).pow 2).const_mul c)) using 1; simp; ring
  have dr : HasDerivAt R (c * e * (z t ^ 2 - N t ^ 2) / R t ^ 2) t := by
    refine ((dq.rpow_const (p := 1 * 3⁻¹) (.inl hq.ne')).const_mul K).congr_deriv ?_
    have hqt : Q t ≠ 0 := hq.ne'
    rw [Real.rpow_sub_one hqt]
    change K * ((b + 2 * c * t) * (1 * 3⁻¹) * (S t / Q t)) = _
    rw [← hsQ, show R t = K * S t from rfl]
    have hK3' : K ^ 3 = 3 * c * e ^ 2 * B := hK3
    generalize K = k at hk hK3' ⊢
    generalize S t = s at hs ⊢
    field_simp [hs, hk]
    dsimp [B, N, z] at hK3' ⊢
    linear_combination (b + 2 * c * t) * hK3'
  let y := N t * (R t)⁻¹
  have hfY : 1 - y ^ 3 = z t ^ 3 / R t ^ 3 := by
    dsimp only [y]
    rw [mul_pow, inv_pow]
    field_simp
    linear_combination hf
  have dy : HasDerivAt (fun x => N x * (R x)⁻¹) (-(c * e * B * z t ^ 2) / R t ^ 4) t := by
    refine (dn.mul (dr.inv hr)).congr_deriv ?_
    simp only [Pi.inv_apply]
    field_simp [hr]
    linear_combination -hf - z t ^ 2 * hBz t
  refine ⟨hk, hr, ?_, _, dy, ?_⟩
  · change 1 - y ^ 3 ≠ 0
    rw [hfY]
    exact div_ne_zero (pow_ne_zero 3 hz) (pow_ne_zero 3 hr)
  · change (-(c * e * B * z t ^ 2) / R t ^ 4) / (1 - y ^ 3) =
      -(K ^ 2 / (3 * c * e)) / ((d + e * t) * S t)
    rw [hfY]
    have hL : z t = c * (d + e * t) := rfl
    rw [hL, show R t = K * S t from rfl]
    have hK3' : K ^ 3 = 3 * c * e ^ 2 * B := hK3
    generalize K = k at hk hK3' ⊢
    generalize S t = s at hs ⊢
    generalize d + e * t = l at hl ⊢
    field_simp [hc, he, hk, hs, hl]
    linear_combination hK3'


end OSR.Toolkit
