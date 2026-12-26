module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.Toolkit.CubeRootQuotient

@[expose] public section

/-! # Differentiating normalized cube roots of quadratic binomials -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The derivative of `arctan (N/D)`. -/
theorem hasDerivAt_arctan_quotient {N D : ℝ → ℝ} {N' D' x S : ℝ} (hN : HasDerivAt N N' x) (hD : HasDerivAt D D' x) (D0 : D x ≠ 0)
    (hS : D x ^ 2 + N x ^ 2 = S) : HasDerivAt (fun v => Real.arctan (N v * (D v)⁻¹)) ((N' * D x - N x * D') / S) x := by
  have S0 : D x ^ 2 + N x ^ 2 ≠ 0 := by positivity
  refine (hN.mul (hD.inv D0)).arctan.congr_deriv ?_
  subst hS
  have e : 1 + (N x * (D x)⁻¹) ^ 2 = (D x ^ 2 + N x ^ 2) / D x ^ 2 := by field_simp
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [e]
  field_simp
  ring

/-- The homogeneous real form of `arctanh (N/D)`, without requiring `D` nonzero. -/
theorem hasDerivAt_half_log_abs_quotient {N D : ℝ → ℝ} {N' D' x S : ℝ}
    (hN : HasDerivAt N N' x) (hD : HasDerivAt D D' x)
    (hS : D x ^ 2 - N x ^ 2 = S) (S0 : S ≠ 0) :
    (D x + N x) * (D x - N x)⁻¹ ≠ 0 ∧
      HasDerivAt (fun v => 2⁻¹ * Real.log ((D v + N v) * (D v - N v)⁻¹)) ((N' * D x - N x * D') / S) x := by
  subst S
  have h1 : D x + N x ≠ 0 := fun h => S0 (by linear_combination (D x - N x) * h)
  have h2 : D x - N x ≠ 0 := fun h => S0 (by linear_combination (D x + N x) * h)
  have h := mul_ne_zero h1 (inv_ne_zero h2)
  refine ⟨h, (((hD.fun_add hN).fun_mul ((hD.fun_sub hN).fun_inv h2)).log h |>.const_mul 2⁻¹).congr_deriv ?_⟩
  rw [show D x ^ 2 - N x ^ 2 = (D x + N x) * (D x - N x) by ring]
  field_simp
  ring

/-- The four slopes in the rules with `c = -3 a d/b`, for `s³ = 1 + X ^ 2` and `B³ = 2`. -/
theorem cube_root_slopes_one_add_sq {s X B σ : ℝ} (hs : s ^ 3 = 1 + X ^ 2) (hB : B ^ 3 = 2) (hσ : 3 * s ^ 2 * σ = 2 * X) (s0 : s ≠ 0) (h4 : s ^ 3 - 4 ≠ 0) :
    X ^ 2 - (3 * (1 - B * s) ^ 2) = (s - B ^ 2) ^ 3 ∧ (1 + B * s) ^ 2 + X ^ 2 = s * (s ^ 2 + B ^ 2 * s + 2 * B) ∧
    s - B ^ 2 ≠ 0 ∧ s ^ 2 + B ^ 2 * s + 2 * B ≠ 0 ∧
    (-(B * σ) * X - (1 - B * s)) / ((s - B ^ 2) ^ 3) = (B * s + 1) / (3 * s ^ 2 * (s - B ^ 2)) ∧
    ((1 + B * s) - X * (B * σ)) / (s * (s ^ 2 + B ^ 2 * s + 2 * B)) = (B * s ^ 3 + 3 * s ^ 2 + 2 * B) / (3 * s ^ 3 * (s ^ 2 + B ^ 2 * s + 2 * B)) ∧
    -1 / (s ^ 3 - 4) + (B * s + 1) / (3 * s ^ 2 * (s - B ^ 2)) + 1 / (3 * s ^ 3) -
      (B * s ^ 3 + 3 * s ^ 2 + 2 * B) / (3 * s ^ 3 * (s ^ 2 + B ^ 2 * s + 2 * B)) = 2 * B ^ 2 / (s * (s ^ 3 - 4)) := by
  have f : (s - B ^ 2) * (s ^ 2 + B ^ 2 * s + 2 * B) = s ^ 3 - 4 := by linear_combination (-B * s - 2) * hB
  have f0 : (s - B ^ 2) * (s ^ 2 + B ^ 2 * s + 2 * B) ≠ 0 := by rw [f]; exact h4
  have n1 := left_ne_zero_of_mul f0
  have n2 := right_ne_zero_of_mul f0
  refine ⟨by linear_combination (-1) * hs + (B ^ 3 - 3 * B * s + 2) * hB, by linear_combination (-1) * hs, n1, n2, ?_, ?_, ?_⟩
  · rw [div_eq_div_iff (pow_ne_zero 3 n1) (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 s0)) n1)]
    linear_combination (2 * (B * s - 2)) * hs + (B ^ 4 * s + B ^ 3 - 3 * B ^ 2 * s ^ 2 - B * s + 3 * X * s ^ 2 * σ + 2) * hB + (-X * (B * s - 2)) * hσ
  · rw [div_eq_div_iff (mul_ne_zero s0 n2) (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 3 s0)) n2)]
    linear_combination (2 * s * (2 * B ^ 2 + B * s ^ 2 + 2 * s)) * hs + (s ^ 2 * (-3 * X * s ^ 2 * σ + 2 * s ^ 3 - 2)) * hB + (-X * s * (2 * B ^ 2 + B * s ^ 2 + 2 * s)) * hσ
  · have num : -3 * s ^ 3 + s * (B * s + 1) * (s ^ 2 + B ^ 2 * s + 2 * B) + (s ^ 3 - 4) - (B * s ^ 3 + 3 * s ^ 2 + 2 * B) * (s - B ^ 2) = 6 * B ^ 2 * s ^ 2 := by
      linear_combination (2 * (s + 1) * (s ^ 2 - s + 1)) * hB
    rw [← f] at num ⊢
    generalize s ^ 2 + B ^ 2 * s + 2 * B = G at *
    field_simp
    linear_combination num

/-- All four terms of the normalized antiderivative, with both hyperbolic tangents in homogeneous logarithmic form. -/
theorem cube_root_one_add_sq_antiderivative {x B : ℝ} (hB : B ^ 3 = 2) (h4 : x ^ 2 - 3 ≠ 0) :
    let S (v : ℝ) := (1 + v ^ 2) ^ (1 * 3⁻¹ : ℝ)
    let N (v : ℝ) := √3 * (1 - B * S v)
    (x + √3) * (x - √3)⁻¹ ≠ 0 ∧ (x + N x) * (x - N x)⁻¹ ≠ 0 ∧ 0 < 1 + B * S x ∧
    HasDerivAt (fun v => (√3)⁻¹ * (2⁻¹ * Real.log ((v + √3) * (v - √3)⁻¹)) +
       (√3)⁻¹ * (2⁻¹ * Real.log ((v + N v) * (v - N v)⁻¹)) +
       3⁻¹ * Real.arctan v - Real.arctan (v * (1 + B * S v)⁻¹))
       (2 * B ^ 2 / (S x * (x ^ 2 - 3))) x := by
  dsimp only
  let S (v : ℝ) := (1 + v ^ 2) ^ (1 * 3⁻¹ : ℝ)
  have hspos : 0 < 1 + x ^ 2 := by positivity
  obtain ⟨hs, -, -, hs0, -⟩ := rpow_thirds hspos
  change S x ^ 3 = 1 + x ^ 2 at hs
  have dX := hasDerivAt_id' x
  have dS0 := ((dX.pow 2).const_add 1).rpow_const (p := (1 * 3⁻¹ : ℝ)) (.inl hspos.ne')
  let σ := (2 * x) * (1 * 3⁻¹) * (1 + x ^ 2) ^ ((1 * 3⁻¹ : ℝ) - 1)
  have dS : HasDerivAt S σ x := dS0.congr_deriv (by simp [σ])
  have hσ : 3 * S x ^ 2 * σ = 2 * x := by
    change 3 * S x ^ 2 * ((2 * x) * (1 * 3⁻¹) * (1 + x ^ 2) ^ ((1 * 3⁻¹ : ℝ) - 1)) = _
    rw [Real.rpow_sub_one hspos.ne']
    change 3 * S x ^ 2 * (2 * x * (1 * 3⁻¹) * (S x / (1 + x ^ 2))) = 2 * x
    field_simp
    rw [hs]; ring
  have sq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have z3 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  obtain ⟨e1, e2, n1, n2, d2, d4, sum⟩ := cube_root_slopes_one_add_sq hs hB hσ hs0.ne' (by rwa [hs, show 1 + x ^ 2 - 4 = x ^ 2 - 3 by ring])
  have B0 : 0 < B := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg B)
    rw [← pow_succ' B 2, hB] at hh
    norm_num at hh
  have e0 : 0 < 1 + B * S x := by positivity
  let N (v : ℝ) := √3 * (1 - B * S v)
  let D (v : ℝ) := 1 + B * S v
  have dN : HasDerivAt N (√3 * (-(B * σ))) x := ((dS.const_mul B).const_sub 1).const_mul _
  have dD : HasDerivAt D (B * σ) x := (dS.const_mul B).const_add 1
  have f1 : x ^ 2 - √(3 : ℝ) ^ 2 = x ^ 2 - 3 := by rw [sq3]
  obtain ⟨nlog1, hlog1⟩ := hasDerivAt_half_log_abs_quotient (hasDerivAt_const x √(3 : ℝ)) dX f1 h4
  obtain ⟨nlog2, hlog2⟩ := hasDerivAt_half_log_abs_quotient dN dX
    (show x ^ 2 - N x ^ 2 = (S x - B ^ 2) ^ 3 by dsimp only [N]; rw [mul_pow, sq3]; exact e1)
    (pow_ne_zero 3 n1)
  have htan := hasDerivAt_arctan_quotient dX dD e0.ne' e2
  refine ⟨nlog1, nlog2, e0, ?_⟩
  change HasDerivAt (fun v => (√3)⁻¹ * (2⁻¹ * Real.log ((v + √3) * (v - √3)⁻¹)) +
       (√3)⁻¹ * (2⁻¹ * Real.log ((v + N v) * (v - N v)⁻¹)) +
       3⁻¹ * Real.arctan v - Real.arctan (v * (D v)⁻¹)) _ x
  refine ((((hlog1.const_mul _).fun_add (hlog2.const_mul _)).fun_add (dX.arctan.const_mul _)).fun_sub htan).congr_deriv ?_
  simp only [zero_mul, zero_sub, mul_one, one_mul, N, D]
  rw [show (√3)⁻¹ * (-√3 / (x ^ 2 - 3)) = -1 / (x ^ 2 - 3) by field_simp,
    show (√3)⁻¹ * ((√3 * -(B * σ) * x - √3 * (1 - B * S x)) / ((S x - B ^ 2) ^ 3)) =
      (-(B * σ) * x - (1 - B * S x)) / ((S x - B ^ 2) ^ 3) by field_simp]
  rw [d2, d4, show 3⁻¹ * (1 / (1 + x ^ 2)) = 1 / (3 * (S x) ^ 3) by rw [hs]; simp only [div_eq_mul_inv, mul_inv]; ring,
    show x ^ 2 - 3 = S x ^ 3 - 4 by rw [hs]; ring]
  simpa only [S, one_mul] using sum

end OSR.Toolkit
