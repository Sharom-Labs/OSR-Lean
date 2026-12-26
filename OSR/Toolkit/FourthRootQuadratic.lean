module

public import OSR.HeadSemantics
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import OSR.Toolkit.CubeRootQuadratic
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Fourth roots of quadratic binomials

The homogeneous logarithm `log |(D + N)/(D - N)| / 2` continues the inverse
hyperbolic tangent wherever both homogeneous factors are nonzero.
-/

namespace OSR.Toolkit

open OSR OSR.FractionalPower OSR.FractionalPower.RealRule

/-- A real power with exponent `1/4` or `3/4` requires a positive base. -/
theorem real_with_heads_pow_defined_quarters (E : HeadInterpretation ℝ) (u : ℝ) :
    ((PowerExtension.realWithHeads E).powDefined u (1 * 4⁻¹) ↔ 0 < u) ∧
    ((PowerExtension.realWithHeads E).powDefined u (3 * 4⁻¹) ↔ 0 < u) ∧
    ((PowerExtension.realWithHeads E).powDefined u 4⁻¹ ↔ 0 < u) := by
  have h (e : ℝ) (he : ¬ ∃ j : ℤ, e = j) :
      (PowerExtension.realWithHeads E).powDefined u e ↔ 0 < u := by
    refine ⟨fun hd => ?_, Or.inl⟩
    rcases hd with hp | ⟨_, hi⟩
    · exact hp
    · exact (he hi).elim
  have h1 : ¬ ∃ j : ℤ, (1 : ℝ) * 4⁻¹ = j := by simpa only [Int.cast_one] using quarter_not_int (k := 1) (Or.inl rfl)
  have h3 : ¬ ∃ j : ℤ, (3 : ℝ) * 4⁻¹ = j := by exact quarter_not_int (k := 3) (Or.inr rfl)
  exact ⟨h _ h1, h _ h3, h _ (by simpa only [one_mul] using h1)⟩

/-- The real fourth root of a quadratic binomial and its slope in algebraic form. -/
theorem hasDerivAt_quadratic_fourth_root {a b x : ℝ} (hx : 0 < a + b * x ^ 2) :
    let W (v : ℝ) := (a + b * v ^ 2) ^ (4⁻¹ : ℝ)
    0 < W x ∧ W x ^ 4 = a + b * x ^ 2 ∧
      HasDerivAt W (b * x / (2 * W x ^ 3)) x := by
  let W (v : ℝ) := (a + b * v ^ 2) ^ (4⁻¹ : ℝ)
  have pos : 0 < W x := Real.rpow_pos_of_pos hx _
  have sq : W x ^ 4 = a + b * x ^ 2 := by
    rw [show W x ^ 4 = (W x) ^ (4 : ℝ) by norm_num]
    exact rpow_quarter hx
  have h := (((hasStrictDerivAt_pow 2 x).const_mul b).const_add a)
  refine ⟨pos, sq, (hasStrictDerivAt_rpow_quarter h hx).hasDerivAt.congr_deriv ?_⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change b * (2 * x) * (W x * (4 * (a + b * x ^ 2))⁻¹) = b * x / (2 * W x ^ 3)
  rw [← sq]
  field_simp [pos.ne']
  ring

/-- Squaring a fourth root gives the positive square root. The three-quarter power is its cube. -/
theorem fourth_root_square_cube {u : ℝ} (hu : 0 < u) :
    (u ^ (4⁻¹ : ℝ)) ^ 2 = √u ∧ (u ^ (3 * 4⁻¹ : ℝ)) = (u ^ (4⁻¹ : ℝ)) ^ 3 := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, Real.sqrt_eq_rpow]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    congr 1
    norm_num

/-- For `a < 0`, the printed inverse hyperbolic tangent has argument of magnitude greater
than one. Its homogeneous logarithmic continuation has no extra singularity. -/
theorem fourth_root_negative_constant_slopes {a b q x : ℝ} {W : ℝ → ℝ} {W' : ℝ}
    (a0 : a ≠ 0) (w0 : 0 < W x) (hq : q ^ 4 * a = -b ^ 2)
    (hw : W x ^ 4 = a + b * x ^ 2) (hW : HasDerivAt W W' x)
    (hSlope : 2 * W x ^ 3 * W' = b * x) (hP : a + W x ^ 4 ≠ 0) :
    let N (v : ℝ) := q * v
    let D (v : ℝ) := √2 * W v
    let F (v : ℝ) := Real.arctan (N v * (D v)⁻¹)
    let G (v : ℝ) := 2⁻¹ * Real.log ((D v + N v) * (D v - N v)⁻¹)
    (D x + N x) * (D x - N x)⁻¹ ≠ 0 ∧
    HasDerivAt (fun v => F v + G v) (2 * √2 * q * a / (W x * (a + W x ^ 4))) x ∧
    HasDerivAt (fun v => G v - F v) (√2 * q ^ 3 * a * x ^ 2 / (W x ^ 3 * (a + W x ^ 4))) x := by
  let w := W x
  have hw' : w ^ 4 = a + b * x ^ 2 := hw
  have hW' : 2 * w ^ 3 * W' = b * x := hSlope
  let p := a + w ^ 4
  let R := √(2 : ℝ)
  have R0 : 0 < R := Real.sqrt_pos.2 (by norm_num)
  have R2 : R ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let U := (R * w) ^ 2 + (q * x) ^ 2
  let V := (R * w) ^ 2 - (q * x) ^ 2
  have e : U * V = p ^ 2 / a := by
    rw [eq_div_iff a0]
    change (((R * w) ^ 2 + (q * x) ^ 2) * ((R * w) ^ 2 - (q * x) ^ 2)) * a = (a + w ^ 4) ^ 2
    rw [show ((R * w) ^ 2 + (q * x) ^ 2) * ((R * w) ^ 2 - (q * x) ^ 2) =
      (R ^ 2) ^ 2 * w ^ 4 - q ^ 4 * x ^ 4 by ring, R2]
    linear_combination -x ^ 4 * hq + (a - b * x ^ 2 - w ^ 4) * hw'
  have UV0 : U * V ≠ 0 := by rw [e]; exact div_ne_zero (pow_ne_zero _ hP) a0
  have U0 := left_ne_zero_of_mul UV0
  have V0 := right_ne_zero_of_mul UV0
  have p0 : p ≠ 0 := hP
  have w0' : w ≠ 0 := w0.ne'
  let N (v : ℝ) := q * v
  let D (v : ℝ) := R * W v
  have dN : HasDerivAt N q x := by simpa [N] using (hasDerivAt_id' x).const_mul q
  have dD : HasDerivAt D (R * W') x := hW.const_mul R
  have hF := hasDerivAt_arctan_quotient dN dD (mul_ne_zero R0.ne' w0') (show (D x) ^ 2 + (N x) ^ 2 = U from rfl)
  obtain ⟨hn, hG⟩ := hasDerivAt_half_log_abs_quotient dN dD (show (D x) ^ 2 - (N x) ^ 2 = V from rfl) V0
  let M := q * (R * w) - q * x * (R * W')
  have m : M * (2 * w ^ 3) = R * q * p := by
    dsimp only [M, p]
    linear_combination R * q * hw' - R * q * x * hW'
  have em : M = R * q * p / (2 * w ^ 3) := (eq_div_iff (by positivity)).2 m
  refine ⟨hn, (hF.fun_add hG).congr_deriv ?_, (hG.fun_sub hF).congr_deriv ?_⟩
  · change M / U + M / V = 2 * R * q * a / (w * p)
    rw [div_add_div _ _ U0 V0, show M * V + U * M = M * (U + V) by ring, e, em]
    rw [show U + V = 2 * R ^ 2 * w ^ 2 by dsimp only [U, V]; ring, R2]
    field_simp
  · change M / V - M / U = R * q ^ 3 * a * x ^ 2 / (w ^ 3 * p)
    rw [div_sub_div _ _ V0 U0, show M * U - V * M = M * (U - V) by ring, mul_comm V U, e, em]
    rw [show U - V = 2 * q ^ 2 * x ^ 2 by dsimp only [U, V]; ring]
    field_simp

/-- Substitute the fourth root into the sum of two elementary fractions with denominator
`A^4 + w^4`. This is the primitive for the integrand with numerator `x`. -/
theorem fourth_root_numerator_x_slopes {A w : ℝ} (A0 : 0 < A) (w0 : 0 < w) :
    let N₁ (v : ℝ) := A ^ 2 - v ^ 2
    let N₂ (v : ℝ) := A ^ 2 + v ^ 2
    let D (v : ℝ) := √2 * A * v
    (D w + N₂ w) * (D w - N₂ w)⁻¹ ≠ 0 ∧
    HasDerivAt (fun v => Real.arctan (N₁ v * (D v)⁻¹) +
      2⁻¹ * Real.log ((D v + N₂ v) * (D v - N₂ v)⁻¹))
      (-(2 * √2 * A * w ^ 2) / (A ^ 4 + w ^ 4)) w := by
  let R := √(2 : ℝ)
  have R0 : 0 < R := Real.sqrt_pos.2 (by norm_num)
  have R2 : R ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have dW := hasDerivAt_id' w
  have dN₁ : HasDerivAt (fun v : ℝ => A ^ 2 - v ^ 2) (-(2 * w)) w := by
    simpa using (dW.fun_pow 2).const_sub (A ^ 2)
  have dN₂ : HasDerivAt (fun v : ℝ => A ^ 2 + v ^ 2) (2 * w) w := by
    simpa using (dW.fun_pow 2).const_add (A ^ 2)
  have dD : HasDerivAt (fun v : ℝ => R * A * v) (R * A) w := by simpa using dW.const_mul (R * A)
  have d0 : R * A * w ≠ 0 := by positivity
  have ad : (R * A * w) ^ 2 + (A ^ 2 - w ^ 2) ^ 2 = A ^ 4 + w ^ 4 := by rw [mul_pow, mul_pow, R2]; ring
  have ld : (R * A * w) ^ 2 - (A ^ 2 + w ^ 2) ^ 2 = -(A ^ 4 + w ^ 4) := by rw [mul_pow, mul_pow, R2]; ring
  have P0 : A ^ 4 + w ^ 4 ≠ 0 := by positivity
  have dF := hasDerivAt_arctan_quotient dN₁ dD d0 ad
  obtain ⟨log0, dG⟩ := hasDerivAt_half_log_abs_quotient dN₂ dD ld (neg_ne_zero.2 P0)
  refine ⟨log0, (dF.fun_add dG).congr_deriv ?_⟩
  change _ = -(2 * R * A * w ^ 2) / (A ^ 4 + w ^ 4)
  rw [div_neg]
  ring

/-- Denominators and scaled numerators of the angular derivatives when `a > 0`. -/
theorem fourth_root_slopes {a b q x w W : ℝ} (hq : q ^ 4 * a = b ^ 2) (hw : w ^ 4 = a + b * x ^ 2) (hW : 2 * w ^ 3 * W = b * x)
    (a0 : 0 < a) (b0 : b ≠ 0) (x0 : x ≠ 0) (w0 : w ≠ 0) :
    (q ^ 3 * x * w) ^ 2 + (b + q ^ 2 * w ^ 2) ^ 2 = b * (a + w ^ 4) * (b + q ^ 2 * w ^ 2) / a ∧
    (q ^ 3 * x * w) ^ 2 - (b + -1 * (q ^ 2 * w ^ 2)) ^ 2 = b * (a + w ^ 4) * (q ^ 2 * w ^ 2 - b) / a ∧
    b + q ^ 2 * w ^ 2 ≠ 0 ∧ q ^ 2 * w ^ 2 - b ≠ 0 ∧ a + w ^ 4 ≠ 0 ∧
    (2 * q ^ 2 * w * W * (q ^ 3 * x * w) - (b + q ^ 2 * w ^ 2) * (q ^ 3 * (w + x * W))) * (2 * w ^ 3) =
      q ^ 3 * (-(q ^ 2 * w ^ 6) - 3 * b * w ^ 4 - a * q ^ 2 * w ^ 2 + a * b) ∧
    (-2 * q ^ 2 * w * W * (q ^ 3 * x * w) - (b + -1 * (q ^ 2 * w ^ 2)) * (q ^ 3 * (w + x * W))) * (2 * w ^ 3) =
      q ^ 3 * (q ^ 2 * w ^ 6 - 3 * b * w ^ 4 + a * q ^ 2 * w ^ 2 + a * b) := by
  have h : (q ^ 2 * w ^ 2 - b) * (b + q ^ 2 * w ^ 2) * a = b ^ 3 * x ^ 2 := by linear_combination w ^ 4 * hq + b ^ 2 * hw
  have h0 : (q ^ 2 * w ^ 2 - b) * (b + q ^ 2 * w ^ 2) * a ≠ 0 := by rw [h]; exact mul_ne_zero (pow_ne_zero 3 b0) (pow_ne_zero 2 x0)
  refine ⟨?_, ?_, right_ne_zero_of_mul (left_ne_zero_of_mul h0), left_ne_zero_of_mul (left_ne_zero_of_mul h0), by positivity, ?_, ?_⟩
  · rw [eq_div_iff a0.ne']; linear_combination (w ^ 2 * (q ^ 2 * x ^ 2 + w ^ 2)) * hq + (-b * q ^ 2 * w ^ 2) * hw
  · rw [eq_div_iff a0.ne']; linear_combination (w ^ 2 * (q * x - w) * (q * x + w)) * hq + (-b * q ^ 2 * w ^ 2) * hw
  · linear_combination (-q ^ 3 * (-b + q ^ 2 * w ^ 2)) * hw + (q ^ 3 * x * (-b + q ^ 2 * w ^ 2)) * hW
  · linear_combination (q ^ 3 * (b + q ^ 2 * w ^ 2)) * hw + (-q ^ 3 * x * (b + q ^ 2 * w ^ 2)) * hW

/-- The numerators of the sum and of the difference of the two slopes in `fourth_root_slopes`. -/
theorem fourth_root_numerators {a b q x w : ℝ} (hq : q ^ 4 * a = b ^ 2) (hw : w ^ 4 = a + b * x ^ 2) :
    ((-(q ^ 2 * w ^ 6) - 3 * b * w ^ 4 - a * q ^ 2 * w ^ 2 + a * b) * (q ^ 2 * w ^ 2 - b) +
        (q ^ 2 * w ^ 6 - 3 * b * w ^ 4 + a * q ^ 2 * w ^ 2 + a * b) * (q ^ 2 * w ^ 2 + b)) * b =
      -4 * (q ^ 2 * w ^ 2) * a * ((q ^ 2 * w ^ 2) ^ 2 - b ^ 2) ∧
    (-(q ^ 2 * w ^ 6) - 3 * b * w ^ 4 - a * q ^ 2 * w ^ 2 + a * b) * (q ^ 2 * w ^ 2 - b) -
        (q ^ 2 * w ^ 6 - 3 * b * w ^ 4 + a * q ^ 2 * w ^ 2 + a * b) * (q ^ 2 * w ^ 2 + b) =
      -2 * b * x ^ 2 * ((q ^ 2 * w ^ 2) ^ 2 - b ^ 2) :=
  ⟨by linear_combination (4 * q ^ 2 * w ^ 6) * hq,
    by linear_combination (-4 * w ^ 4) * hq + (-2 * (-b + q ^ 2 * w ^ 2) * (b + q ^ 2 * w ^ 2)) * hw⟩

/-- Derivatives of the sum and difference of the two angles for a positive constant. -/
theorem fourth_root_positive_constant_slopes {a b q x : ℝ} {W : ℝ → ℝ} {W' : ℝ}
    (a0 : 0 < a) (b0 : b ≠ 0) (q0 : q ≠ 0) (x0 : x ≠ 0) (w0 : 0 < W x)
    (hq : q ^ 4 * a = b ^ 2) (hw : W x ^ 4 = a + b * x ^ 2) (hW : HasDerivAt W W' x)
    (hSlope : 2 * W x ^ 3 * W' = b * x) :
    let N₁ (v : ℝ) := b + q ^ 2 * W v ^ 2
    let N₂ (v : ℝ) := b + -1 * (q ^ 2 * W v ^ 2)
    let D (v : ℝ) := q ^ 3 * v * W v
    let F (v : ℝ) := Real.arctan (N₁ v * (D v)⁻¹)
    let G (v : ℝ) := 2⁻¹ * Real.log ((D v + N₂ v) * (D v - N₂ v)⁻¹)
    (D x + N₂ x) * (D x - N₂ x)⁻¹ ≠ 0 ∧
    HasDerivAt (fun v => F v + G v) (-(2 * q ^ 5 * a ^ 2) / (b ^ 2 * W x * (a + W x ^ 4))) x ∧
    HasDerivAt (fun v => G v - F v) (q ^ 3 * a * x ^ 2 / (W x ^ 3 * (a + W x ^ 4))) x := by
  let w := W x
  let p := a + w ^ 4
  let B := b + q ^ 2 * w ^ 2
  let C := q ^ 2 * w ^ 2 - b
  obtain ⟨u, v, B0, C0, p0, m, n⟩ := fourth_root_slopes hq hw hSlope a0 b0 x0 w0.ne'
  obtain ⟨addNum, subNum⟩ := fourth_root_numerators hq hw
  let N₁ (v : ℝ) := b + q ^ 2 * W v ^ 2
  let N₂ (v : ℝ) := b + -1 * (q ^ 2 * W v ^ 2)
  let D (v : ℝ) := q ^ 3 * v * W v
  have d1 : HasDerivAt N₁ (2 * q ^ 2 * w * W') x := by
    refine ((hW.fun_pow 2).const_mul (q ^ 2) |>.const_add b).congr_deriv ?_
    ring
  have d2 : HasDerivAt N₂ (-2 * q ^ 2 * w * W') x := by
    refine (((hW.fun_pow 2).const_mul (q ^ 2) |>.const_mul (-1)).const_add b).congr_deriv ?_
    ring
  have dD : HasDerivAt D (q ^ 3 * (w + x * W')) x := by
    refine (((hasDerivAt_id' x).const_mul (q ^ 3)).fun_mul hW).congr_deriv ?_
    ring
  have d0 : D x ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ q0) x0) w0.ne'
  have V0 : b * p * C / a ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero b0 p0) C0) a0.ne'
  have dF := hasDerivAt_arctan_quotient d1 dD d0 u
  obtain ⟨hn, dG⟩ := hasDerivAt_half_log_abs_quotient d2 dD v V0
  let M := -(q ^ 2 * w ^ 6) - 3 * b * w ^ 4 - a * q ^ 2 * w ^ 2 + a * b
  let N := q ^ 2 * w ^ 6 - 3 * b * w ^ 4 + a * q ^ 2 * w ^ 2 + a * b
  have nz : 2 * w ^ 3 ≠ 0 := by positivity
  have dm := (eq_div_iff nz).2 m
  have dn := (eq_div_iff nz).2 n
  have f (k K : ℝ) : q ^ 3 * k / (2 * w ^ 3) / (b * p * K / a) = q ^ 3 * a / (2 * w ^ 3 * b * p) * (k / K) := by
    by_cases K0 : K = 0
    · simp [K0]
    · field_simp [w0.ne', b0, show p ≠ 0 from p0, a0.ne']
  have bc : ((q ^ 2 * w ^ 2) ^ 2 - b ^ 2) = B * C := by dsimp only [B, C]; ring
  rw [bc] at addNum subNum
  have eAdd : M * C + B * N = -4 * q ^ 2 * w ^ 2 * a * (B * C) / b := by
    rw [eq_div_iff b0]
    convert addNum using 1 <;> ring
  have eSub : N * B - C * M = 2 * b * x ^ 2 * (B * C) := by
    linear_combination -subNum
  refine ⟨hn, (dF.fun_add dG).congr_deriv ?_, (dG.fun_sub dF).congr_deriv ?_⟩
  · change _ = -(2 * q ^ 5 * a ^ 2) / (b ^ 2 * w * p)
    rw [dm, dn, f, f]
    change _ * (M / B) + _ * (N / C) = _
    rw [← mul_add, div_add_div _ _ B0 C0, eAdd]
    field_simp [w0.ne', b0, show p ≠ 0 from p0, show B ≠ 0 from B0, show C ≠ 0 from C0]
    ring
  · change _ = q ^ 3 * a * x ^ 2 / (w ^ 3 * p)
    rw [dm, dn, f, f]
    change _ * (N / C) - _ * (M / B) = _
    rw [← mul_sub, div_sub_div _ _ C0 B0, eSub]
    field_simp [w0.ne', b0, show p ≠ 0 from p0, show B ≠ 0 from B0, show C ≠ 0 from C0]
    ring

end OSR.Toolkit
