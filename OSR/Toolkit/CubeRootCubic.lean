module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.Toolkit.CubeRootQuadratic
import OSR.Toolkit.CubeRootQuotient

@[expose] public section

namespace OSR.Toolkit

/-- The two normalized fractions needed after substituting `y = k*x/w`,
where `w` is a cube root of a cubic binomial. The logs are of absolute values. -/
theorem cubic_binomial_normalized_slopes {y : ℝ} (h : 1 - y ^ 3 ≠ 0) :
    let F (v : ℝ) := (√3)⁻¹ * Real.arctan ((1 + 2 * v) * (√3)⁻¹)
    let G (v : ℝ) := 6⁻¹ * Real.log (1 - v ^ 3) - 2⁻¹ * Real.log (1 - v)
    1 - y ≠ 0 ∧ HasDerivAt (fun v => F v + G v) (1 / (1 - y ^ 3)) y ∧
      HasDerivAt (fun v => G v - F v) (y / (1 - y ^ 3)) y := by
  let R := √(3 : ℝ)
  have R0 : R ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have R2 : R ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let Q := 1 + y + y ^ 2
  have hQ : Q ≠ 0 := by dsimp only [Q]; nlinarith [sq_nonneg (2 * y + 1)]
  have fact : 1 - y ^ 3 = (1 - y) * Q := by dsimp only [Q]; ring
  have hL : 1 - y ≠ 0 := left_ne_zero_of_mul (fact ▸ h)
  have hN : HasDerivAt (fun v : ℝ => 1 + 2 * v) 2 y := by
    simpa using ((hasDerivAt_id' y).const_mul 2).const_add 1
  have hD : R ^ 2 + (1 + 2 * y) ^ 2 = 4 * Q := by rw [R2]; dsimp only [Q]; ring
  have hF := (hasDerivAt_arctan_quotient hN (hasDerivAt_const y R) R0 hD).const_mul R⁻¹
  have dF : HasDerivAt _ (1 / (2 * Q)) y := hF.congr_deriv (by field_simp [hQ, R0]; ring)
  have dG₁ : HasDerivAt (fun v => Real.log (1 - v ^ 3)) (-(3 * y ^ 2) / (1 - y ^ 3)) y := by
    simpa only [mul_one, Nat.cast_ofNat, Nat.reduceSub] using (((hasDerivAt_id' y).fun_pow 3).const_sub 1).log h
  have dG₂ : HasDerivAt (fun v => Real.log (1 - v)) (-1 / (1 - y)) y :=
    ((hasDerivAt_id' y).const_sub 1).log hL
  have dG := (dG₁.const_mul 6⁻¹).fun_sub (dG₂.const_mul 2⁻¹)
  refine ⟨hL, (dF.fun_add dG).congr_deriv ?_, (dG.fun_sub dF).congr_deriv ?_⟩
  · rw [fact]
    field_simp [hQ, hL]
    dsimp only [Q]
    ring
  · rw [fact]
    field_simp [hQ, hL]
    dsimp only [Q]
    ring

/-- The normalized substitution for both numerators, as an identity on a
cubic binomial. The remaining cubic factor `w^3 - k^3*x^3` need not be positive. -/
theorem cubic_binomial_substitution_slopes {a b k x : ℝ} {W : ℝ → ℝ} {W' : ℝ}
    (hw : W x ^ 3 = a + b * x ^ 3) (hW : HasDerivAt W W' x)
    (hSlope : W x ^ 2 * W' = b * x ^ 2) (w0 : W x ≠ 0)
    (hJ : W x ^ 3 - k ^ 3 * x ^ 3 ≠ 0) :
    let Y (v : ℝ) := k * v * (W v)⁻¹
    let F (v : ℝ) := (√3)⁻¹ * Real.arctan ((1 + 2 * Y v) * (√3)⁻¹)
    let G (v : ℝ) := 6⁻¹ * Real.log (1 - (Y v) ^ 3) - 2⁻¹ * Real.log (1 - Y v)
    1 - (Y x) ^ 3 ≠ 0 ∧ 1 - Y x ≠ 0 ∧
    HasDerivAt (fun v => F v + G v) (k * a / (W x * (W x ^ 3 - k ^ 3 * x ^ 3))) x ∧
    HasDerivAt (fun v => G v - F v) (k ^ 2 * a * x / (W x ^ 2 * (W x ^ 3 - k ^ 3 * x ^ 3))) x := by
  let Y (v : ℝ) := k * v * (W v)⁻¹
  let J := W x ^ 3 - k ^ 3 * x ^ 3
  have fact : 1 - Y x ^ 3 = J / W x ^ 3 := by
    dsimp only [Y, J]
    field_simp [w0]
  have hY := ((hasDerivAt_id' x).const_mul k).fun_mul (hW.fun_inv w0)
  have dY : HasDerivAt Y (k * a / W x ^ 4) x := hY.congr_deriv (by
    simp only [id, mul_one]
    field_simp [w0]
    linear_combination k * hw - k * x * hSlope)
  have y0 : 1 - Y x ^ 3 ≠ 0 := by rw [fact]; exact div_ne_zero hJ (pow_ne_zero 3 w0)
  obtain ⟨y1, dF, dG⟩ := cubic_binomial_normalized_slopes y0
  refine ⟨y0, y1, (dF.comp x dY).congr_deriv ?_, (dG.comp x dY).congr_deriv ?_⟩
  · rw [fact]
    field_simp [w0, show J ≠ 0 from hJ]
    dsimp only [J]
    ring
  · rw [fact]
    dsimp only [Y]
    field_simp [w0, show J ≠ 0 from hJ]
    dsimp only [J]
    ring

/-- Slope and algebraic identity for the real one-third power of a cubic binomial. -/
theorem hasDerivAt_cubic_cube_root {a b x : ℝ} (hx : 0 < a + b * x ^ 3) :
    let W (v : ℝ) := (a + b * v ^ 3) ^ (1 * 3⁻¹ : ℝ)
    0 < W x ∧ W x ^ 3 = a + b * x ^ 3 ∧
      HasDerivAt W (b * x ^ 2 / W x ^ 2) x := by
  let W (v : ℝ) := (a + b * v ^ 3) ^ (1 * 3⁻¹ : ℝ)
  obtain ⟨h3, _, _, w0, _⟩ := rpow_thirds hx
  have h : HasDerivAt (fun v => a + b * v ^ 3) (b * (3 * x ^ 2)) x := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, mul_one] using (((hasDerivAt_id' x).fun_pow 3).const_mul b).const_add a
  refine ⟨w0, h3, (h.rpow_const (p := (1 * 3⁻¹ : ℝ)) (.inl hx.ne')).congr_deriv ?_⟩
  rw [Real.rpow_sub_one hx.ne']
  change b * (3 * x ^ 2) * (1 * 3⁻¹) * (W x / (a + b * x ^ 3)) = b * x ^ 2 / W x ^ 2
  rw [← (show W x ^ 3 = _ from h3)]
  field_simp [show W x ≠ 0 from w0.ne']

end OSR.Toolkit
