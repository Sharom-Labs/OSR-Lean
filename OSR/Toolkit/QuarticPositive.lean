module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import OSR.Toolkit.CubeRootQuadratic

@[expose] public section

namespace OSR.Toolkit

/-- Partial fractions for `1/(1+y⁴)` and `y²/(1+y⁴)`, with both quadratic
logarithms defined on the whole real line. -/
theorem quartic_positive_primitive_slopes (y : ℝ) :
    let R := √(2 : ℝ)
    let Q₁ (v : ℝ) := 1 + v ^ 2 + R * v
    let Q₂ (v : ℝ) := 1 + v ^ 2 - R * v
    let F (v : ℝ) := (2 * R)⁻¹ * (Real.arctan (R * v + 1) + Real.arctan (R * v - 1))
    let G (v : ℝ) := (4 * R)⁻¹ * (Real.log (Q₁ v) - Real.log (Q₂ v))
    0 < Q₁ y ∧ 0 < Q₂ y ∧
    HasDerivAt (fun v => F v + G v) (1 / (1 + y ^ 4)) y ∧
    HasDerivAt (fun v => F v - G v) (y ^ 2 / (1 + y ^ 4)) y := by
  let R := √(2 : ℝ)
  have R0 : 0 < R := Real.sqrt_pos.2 (by norm_num)
  have R2 : R ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let Q₁ (v : ℝ) := 1 + v ^ 2 + R * v
  let Q₂ (v : ℝ) := 1 + v ^ 2 - R * v
  have q1 : 0 < Q₁ y := by dsimp only [Q₁]; nlinarith [sq_nonneg (2 * y + R)]
  have q2 : 0 < Q₂ y := by dsimp only [Q₂]; nlinarith [sq_nonneg (2 * y - R)]
  have fac : Q₁ y * Q₂ y = 1 + y ^ 4 := by
    dsimp only [Q₁, Q₂]
    linear_combination -y ^ 2 * R2
  have dZ : HasDerivAt (fun v => R * v) R y := by simpa using (hasDerivAt_id' y).const_mul R
  have dU : HasDerivAt (fun v => 1 + v ^ 2) (2 * y) y := by
    simpa using ((hasDerivAt_id' y).fun_pow 2).const_add 1
  have dQ₁ : HasDerivAt Q₁ (2 * y + R) y := dU.fun_add dZ
  have dQ₂ : HasDerivAt Q₂ (2 * y - R) y := dU.fun_sub dZ
  have den₁ : 1 + (R * y + 1) ^ 2 = 2 * Q₁ y := by dsimp only [Q₁]; linear_combination y ^ 2 * R2
  have den₂ : 1 + (R * y - 1) ^ 2 = 2 * Q₂ y := by dsimp only [Q₂]; linear_combination y ^ 2 * R2
  have dF₁ := (dZ.add_const 1).arctan.congr_deriv (show _ = R / (2 * Q₁ y) by
    change 1 / (1 + (R * y + 1) ^ 2) * R = _
    rw [den₁, one_div, div_eq_mul_inv, mul_comm])
  have dF₂ := (dZ.sub_const 1).arctan.congr_deriv (show _ = R / (2 * Q₂ y) by
    change 1 / (1 + (R * y - 1) ^ 2) * R = _
    rw [den₂, one_div, div_eq_mul_inv, mul_comm])
  have dF := (dF₁.fun_add dF₂).const_mul (2 * R)⁻¹
  have dG := ((dQ₁.log q1.ne').fun_sub (dQ₂.log q2.ne')).const_mul (4 * R)⁻¹
  refine ⟨q1, q2, (dF.fun_add dG).congr_deriv ?_, (dF.fun_sub dG).congr_deriv ?_⟩
  · rw [← fac]
    field_simp [R0.ne', q1.ne', q2.ne']
    dsimp only [Q₁, Q₂]
    ring
  · rw [← fac]
    field_simp [R0.ne', q1.ne', q2.ne']
    dsimp only [Q₁, Q₂]
    ring

/-- For the positive-constant fourth-root rules, `Y = q*x/(√2*w)` gives
`1 + Y⁴ = (a + w⁴)²/(4*a*w⁴)`. This substitution is regular also at `x = 0`. -/
theorem quartic_positive_substitution_slopes {a b q x : ℝ} {W : ℝ → ℝ} {W' : ℝ}
    (a0 : 0 < a) (w0 : 0 < W x) (hq : q ^ 4 * a = b ^ 2)
    (hw : W x ^ 4 = a + b * x ^ 2) (hW : HasDerivAt W W' x) (hSlope : 2 * W x ^ 3 * W' = b * x) :
    let R := √(2 : ℝ)
    let Y (v : ℝ) := q * v * (R * W v)⁻¹
    let Q₁ (v : ℝ) := 1 + Y v ^ 2 + R * Y v
    let Q₂ (v : ℝ) := 1 + Y v ^ 2 - R * Y v
    let F (v : ℝ) := (2 * R)⁻¹ * (Real.arctan (R * Y v + 1) + Real.arctan (R * Y v - 1))
    let G (v : ℝ) := (4 * R)⁻¹ * (Real.log (Q₁ v) - Real.log (Q₂ v))
    0 < Q₁ x ∧ 0 < Q₂ x ∧
    HasDerivAt (fun v => F v + G v) (R * q * a / (W x * (a + W x ^ 4))) x ∧
    HasDerivAt (fun v => F v - G v) (q ^ 3 * a * x ^ 2 / (R * W x ^ 3 * (a + W x ^ 4))) x := by
  let R := √(2 : ℝ)
  have R0 : 0 < R := Real.sqrt_pos.2 (by norm_num)
  have R2 : R ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let w := W x
  let p := a + w ^ 4
  let Y (v : ℝ) := q * v * (R * W v)⁻¹
  have ws : w ^ 4 = a + b * x ^ 2 := hw
  have ds : 2 * w ^ 3 * W' = b * x := hSlope
  have p0 : p ≠ 0 := by positivity
  have fact : 1 + Y x ^ 4 = p ^ 2 / (4 * a * w ^ 4) := by
    change 1 + (q * x * (R * w)⁻¹) ^ 4 = _
    rw [mul_pow, mul_pow, inv_pow, mul_pow, show R ^ 4 = 4 by rw [show R ^ 4 = (R ^ 2) ^ 2 by ring, R2]; norm_num]
    field_simp [a0.ne', show w ≠ 0 from w0.ne']
    dsimp only [p]
    linear_combination x ^ 4 * hq + (a - b * x ^ 2 - w ^ 4) * ws
  have dN : HasDerivAt (fun v => q * v) q x := by simpa using (hasDerivAt_id' x).const_mul q
  have dD := hW.const_mul R
  have dY : HasDerivAt Y (q * p / (2 * R * w ^ 5)) x := by
    refine (dN.fun_mul (dD.fun_inv (mul_ne_zero R0.ne' w0.ne'))).congr_deriv ?_
    change q * (R * w)⁻¹ + q * x * (-(R * W') / (R * w) ^ 2) = _
    field_simp [R0.ne', show w ≠ 0 from w0.ne']
    dsimp only [p]
    linear_combination q * ws - q * x * ds
  obtain ⟨q1, q2, dF, dG⟩ := quartic_positive_primitive_slopes (Y x)
  refine ⟨q1, q2, (dF.comp x dY).congr_deriv ?_, (dG.comp x dY).congr_deriv ?_⟩
  · rw [fact]
    change _ = R * q * a / (w * p)
    field_simp [R0.ne', show w ≠ 0 from w0.ne', p0]
    rw [R2]
    ring
  · rw [fact]
    change (q * x * (R * w)⁻¹) ^ 2 / (p ^ 2 / (4 * a * w ^ 4)) * (q * p / (2 * R * w ^ 5)) = _
    field_simp [R0.ne', show w ≠ 0 from w0.ne', p0]
    rw [show R ^ 3 = 2 * R by rw [pow_succ, R2]]
    ring

end OSR.Toolkit
