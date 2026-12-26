module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.MathlibImports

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

/-- After cancellation of the common factor `X`, neither denominator vanishes at `X = 0`. -/
private theorem cube_root_nine_slopes {s x σ j : ℝ} (hj : j ^ 2 = 1)
    (hs : s ^ 3 = 1 + j * x ^ 2) (hσ : 3 * s ^ 2 * σ = 2 * j * x) (s0 : 0 < s) :
    let T := s ^ 2 + s + 1
    (3 * T ^ 2) ^ 2 + j * (x ^ 3) ^ 2 = T ^ 3 * (s + 2) ^ 3 ∧
    T ^ 2 - j * 3 * x ^ 2 = T * (s ^ 2 - 2 * s + 4) ∧
    (3 * x ^ 2 * (3 * T ^ 2) - x ^ 3 * (3 * (2 * T * ((2 * s + 1) * σ)))) /
      (T ^ 3 * (s + 2) ^ 3) = j * (s - 1) / (s ^ 2 * (s + 2)) ∧
    (-j * T + j * x * ((2 * s + 1) * σ)) / (T * (s ^ 2 - 2 * s + 4)) =
      j * (s ^ 2 - 2 * s - 2) / (3 * s ^ 2 * (s ^ 2 - 2 * s + 4)) ∧
    j * 3 / (9 + j * x ^ 2) + j * (s - 1) / (s ^ 2 * (s + 2)) -
      j * (s ^ 2 - 2 * s - 2) / (s ^ 2 * (s ^ 2 - 2 * s + 4)) = j * 12 / (s * (9 + j * x ^ 2)) := by
  let T := s ^ 2 + s + 1
  have T0 : 0 < T := by positivity
  have s2 : 0 < s + 2 := by positivity
  have U0 : 0 < s ^ 2 - 2 * s + 4 := by nlinarith [sq_nonneg (s - 1)]
  have h1 : x ^ 2 = j * (s - 1) * T := by
    dsimp only [T]
    linear_combination -j * hs - x ^ 2 * hj
  have h2 : j * x ^ 2 = (s - 1) * T := by dsimp only [T]; linear_combination -hs
  have h3 : 9 + j * x ^ 2 = (s + 2) * (s ^ 2 - 2 * s + 4) := by linear_combination -hs
  change _ ∧ T ^ 2 - j * 3 * x ^ 2 = _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (3 * T ^ 2) ^ 2 + j * (x ^ 3) ^ 2 = _
    rw [show j * (x ^ 3) ^ 2 = (j * x ^ 2) ^ 3 by rw [mul_pow, pow_succ' j 2, hj, mul_one, pow_right_comm x], h2]
    dsimp only [T]
    ring
  · rw [show j * 3 * x ^ 2 = 3 * (j * x ^ 2) by ring, h2]
    dsimp [T]; ring
  · rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ T0.ne') (pow_ne_zero _ s2.ne')) (mul_ne_zero (pow_ne_zero _ s0.ne') s2.ne')]
    have eq : x ^ 3 * σ * (3 * s ^ 2) = 2 * j * (x ^ 2) ^ 2 := by linear_combination x ^ 3 * hσ
    dsimp only [T] at h1 h2 ⊢
    linear_combination -2 * (s ^ 2 + s + 1) * (2 * s + 1) * (s + 2) * eq +
      (9 * (s ^ 2 + s + 1) ^ 2 * s ^ 2 * (s + 2) - 4 * (s ^ 2 + s + 1) * (2 * s + 1) * (s + 2) * (j * x ^ 2 + (s - 1) * (s ^ 2 + s + 1))) * h1
      - 4 * x ^ 2 * (s ^ 2 + s + 1) ^ 2 * (2 * s + 1) * (s + 2) * (s - 1) * hj
  · rw [div_eq_div_iff (mul_ne_zero T0.ne' U0.ne') (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero _ s0.ne')) U0.ne')]
    dsimp only [T] at h1 ⊢
    linear_combination j * x * (2 * s + 1) * (s ^ 2 - 2 * s + 4) * hσ + 2 * (2 * s + 1) * (s ^ 2 - 2 * s + 4) * (h1 + x ^ 2 * hj)
  · rw [h3]
    have V0 := (mul_pos s2 U0).ne'
    have U0' : 4 - s * 2 + s ^ 2 ≠ 0 := by convert U0.ne' using 1; ring
    field_simp [s0.ne', s2.ne', U0.ne']
    ring_nf
    field_simp [U0']
    ring

/-- Normalized real antiderivative for the `9 + X²` denominator, including `X = 0`. -/
theorem cube_root_nine_add_sq_antiderivative {x : ℝ} (hx : 0 < 1 + x ^ 2) :
    let S (v : ℝ) := (1 + v ^ 2) ^ (1 * 3⁻¹ : ℝ)
    let T (v : ℝ) := S v ^ 2 + S v + 1
    0 < T x ∧ (T x + (-(√3) * x)) * (T x - (-(√3) * x))⁻¹ ≠ 0 ∧
    HasDerivAt (fun v => Real.arctan (v * (3 : ℝ)⁻¹) + Real.arctan (v ^ 3 * (3 * T v ^ 2)⁻¹) - 3 * (√3)⁻¹ * (2⁻¹ * Real.log ((T v + (-(√3) * v)) * (T v - (-(√3) * v))⁻¹)))
      (12 / (S x * (9 + x ^ 2))) x := by
  let S (v : ℝ) := (1 + v ^ 2) ^ (1 * 3⁻¹ : ℝ)
  let T (v : ℝ) := S v ^ 2 + S v + 1
  let s := S x
  obtain ⟨hs, -, -, s0, -⟩ := rpow_thirds hx
  change s ^ 3 = 1 + x ^ 2 at hs
  change 0 < s at s0
  have dX := hasDerivAt_id' x
  have dZ : HasDerivAt (fun v : ℝ => 1 + v ^ 2) ((2 * x)) x := by
    simpa using (dX.pow 2).const_add 1
  let σ := ((2 * x)) * (1 * 3⁻¹) * (1 + x ^ 2) ^ ((1 * 3⁻¹ : ℝ) - 1)
  have dS : HasDerivAt S σ x := dZ.rpow_const (.inl hx.ne')
  have hσ : 3 * s ^ 2 * σ = (2 * x) := by
    dsimp only [σ]
    rw [Real.rpow_sub_one hx.ne']
    change 3 * s ^ 2 * ((2 * x) * (1 * 3⁻¹) * (s / (1 + x ^ 2))) = _
    field_simp
    rw [hs]; ring
  have hT : 0 < T x := by change 0 < s ^ 2 + s + 1; positivity
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have r3 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have dT : HasDerivAt T ((2 * s + 1) * σ) x := by
    refine (((dS.fun_pow 2).fun_add dS).add_const 1).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, s]; ring
  have dMidD : HasDerivAt (fun v => 3 * T v ^ 2) (3 * (2 * T x * ((2 * s + 1) * σ))) x := by
    simpa using (dT.pow 2).const_mul 3
  have dMidN : HasDerivAt (fun v => v ^ 3) (3 * x ^ 2) x := by simpa using dX.fun_pow 3
  have hj : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hsj : s ^ 3 = 1 + (1 : ℝ) * x ^ 2 := by simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using hs
  have hσj : 3 * s ^ 2 * σ = 2 * (1 : ℝ) * x := by simpa only [mul_one, mul_neg, neg_mul] using hσ
  obtain ⟨hm, hl, hm', hl', sum⟩ := cube_root_nine_slopes hj hsj hσj s0
  change (3 * T x ^ 2) ^ 2 + (1 : ℝ) * (x ^ 3) ^ 2 = T x ^ 3 * (s + 2) ^ 3 at hm
  change T x ^ 2 - (1 : ℝ) * 3 * x ^ 2 = T x * (s ^ 2 - 2 * s + 4) at hl
  change (3 * x ^ 2 * (3 * T x ^ 2) - x ^ 3 * (3 * (2 * T x * ((2 * s + 1) * σ)))) / _ = _ at hm'
  change ((-(1 : ℝ)) * T x + (1 : ℝ) * x * ((2 * s + 1) * σ)) / _ = _ at hl'
  simp only [one_mul, neg_one_mul, neg_neg, sub_neg_eq_add, mul_one, mul_neg, neg_mul, ← sub_eq_add_neg] at hm hl hm' hl' sum
  have p : 0 < s ^ 2 - 2 * s + 4 := by nlinarith [sq_nonneg (s - 1)]
  have dLastN : HasDerivAt (fun v => (-(√3 : ℝ)) * v) (-(√3 : ℝ)) x := by
    simpa using dX.const_mul (-(√3 : ℝ))
  obtain ⟨ln, dLast⟩ := hasDerivAt_half_log_abs_quotient dLastN dT
    (show T x ^ 2 - (-(√3 : ℝ) * x) ^ 2 = _ by rw [mul_pow, neg_sq, h3]; exact hl) (mul_pos hT p).ne'
  have dMid := hasDerivAt_arctan_quotient dMidN dMidD (show 3 * T x ^ 2 ≠ 0 by positivity) hm
  have dFirst := hasDerivAt_arctan_quotient dX (hasDerivAt_const x (3 : ℝ)) (by norm_num) (show (3 : ℝ) ^ 2 + x ^ 2 = 9 + x ^ 2 by norm_num)
  refine ⟨hT, ln, ((dFirst.fun_add dMid).fun_sub (dLast.const_mul (3 * (√3)⁻¹))).congr_deriv ?_⟩
  simp only [mul_zero, sub_zero, one_mul]
  rw [hm']
  rw [show 3 * (√3)⁻¹ * ((-√(3 : ℝ) * T x - (-√(3 : ℝ) * x) * ((2 * s + 1) * σ)) / (T x * (s ^ 2 - 2 * s + 4))) =
    3 * ((-T x + x * ((2 * s + 1) * σ)) / (T x * (s ^ 2 - 2 * s + 4))) by field_simp; ring, hl']
  simp only [div_eq_mul_inv, mul_inv, neg_mul] at sum ⊢
  rw [show (1 + x ^ 2) ^ (3⁻¹ : ℝ) = s by simp only [s, S, one_mul], ← sum]
  ring

/-- Normalized real antiderivative for the `9 - X²` denominator, including `X = 0`. -/
theorem cube_root_nine_sub_sq_antiderivative {x : ℝ} (hx : 0 < 1 - x ^ 2) :
    let S (v : ℝ) := (1 - v ^ 2) ^ (1 * 3⁻¹ : ℝ)
    let T (v : ℝ) := S v ^ 2 + S v + 1
    0 < T x ∧ (3 + x) * (3 - x)⁻¹ ≠ 0 ∧
    (3 * T x ^ 2 + x ^ 3) * (3 * T x ^ 2 - x ^ 3)⁻¹ ≠ 0 ∧
    HasDerivAt (fun v => -(2⁻¹ * Real.log ((3 + v) * (3 - v)⁻¹)) + 2⁻¹ * Real.log ((3 * T v ^ 2 + v ^ 3) * (3 * T v ^ 2 - v ^ 3)⁻¹) - 3 * (√3)⁻¹ * (Real.arctan ((√3 * v) * (T v)⁻¹)))
      (-12 / (S x * (9 - x ^ 2))) x := by
  let S (v : ℝ) := (1 - v ^ 2) ^ (1 * 3⁻¹ : ℝ)
  let T (v : ℝ) := S v ^ 2 + S v + 1
  let s := S x
  obtain ⟨hs, -, -, s0, -⟩ := rpow_thirds hx
  change s ^ 3 = 1 - x ^ 2 at hs
  change 0 < s at s0
  have dX := hasDerivAt_id' x
  have dZ : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-(2 * x)) x := by
    simpa using (dX.pow 2).const_sub 1
  let σ := (-(2 * x)) * (1 * 3⁻¹) * (1 - x ^ 2) ^ ((1 * 3⁻¹ : ℝ) - 1)
  have dS : HasDerivAt S σ x := dZ.rpow_const (.inl hx.ne')
  have hσ : 3 * s ^ 2 * σ = -(2 * x) := by
    dsimp only [σ]
    rw [Real.rpow_sub_one hx.ne']
    change 3 * s ^ 2 * (-(2 * x) * (1 * 3⁻¹) * (s / (1 - x ^ 2))) = _
    field_simp
    rw [hs]; ring
  have hT : 0 < T x := by change 0 < s ^ 2 + s + 1; positivity
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have r3 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have dT : HasDerivAt T ((2 * s + 1) * σ) x := by
    refine (((dS.fun_pow 2).fun_add dS).add_const 1).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, s]; ring
  have dMidD : HasDerivAt (fun v => 3 * T v ^ 2) (3 * (2 * T x * ((2 * s + 1) * σ))) x := by
    simpa using (dT.pow 2).const_mul 3
  have dMidN : HasDerivAt (fun v => v ^ 3) (3 * x ^ 2) x := by simpa using dX.fun_pow 3
  have hj : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hsj : s ^ 3 = 1 + (-1 : ℝ) * x ^ 2 := by simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using hs
  have hσj : 3 * s ^ 2 * σ = 2 * (-1 : ℝ) * x := by simpa only [mul_one, mul_neg, neg_mul] using hσ
  obtain ⟨hm, hl, hm', hl', sum⟩ := cube_root_nine_slopes hj hsj hσj s0
  change (3 * T x ^ 2) ^ 2 + (-1 : ℝ) * (x ^ 3) ^ 2 = T x ^ 3 * (s + 2) ^ 3 at hm
  change T x ^ 2 - (-1 : ℝ) * 3 * x ^ 2 = T x * (s ^ 2 - 2 * s + 4) at hl
  change (3 * x ^ 2 * (3 * T x ^ 2) - x ^ 3 * (3 * (2 * T x * ((2 * s + 1) * σ)))) / _ = _ at hm'
  change ((-(-1 : ℝ)) * T x + (-1 : ℝ) * x * ((2 * s + 1) * σ)) / _ = _ at hl'
  simp only [one_mul, neg_one_mul, neg_neg, sub_neg_eq_add, mul_one, mul_neg, neg_mul, ← sub_eq_add_neg] at hm hl hm' hl' sum
  have p : 0 < s ^ 2 - 2 * s + 4 := by nlinarith [sq_nonneg (s - 1)]
  have dLastN : HasDerivAt (fun v => (√3 : ℝ) * v) (√3 : ℝ) x := by
    simpa using dX.const_mul (√3 : ℝ)
  obtain ⟨ln₁, dFirst⟩ := hasDerivAt_half_log_abs_quotient dX (hasDerivAt_const x (3 : ℝ))
    (show (3 : ℝ) ^ 2 - x ^ 2 = 9 - x ^ 2 by norm_num) (by linarith)
  obtain ⟨ln₂, dMid⟩ := hasDerivAt_half_log_abs_quotient dMidN dMidD hm (by positivity)
  have dLast := hasDerivAt_arctan_quotient dLastN dT hT.ne'
    (show T x ^ 2 + (√(3 : ℝ) * x) ^ 2 = T x * (s ^ 2 - 2 * s + 4) by rw [mul_pow, h3]; exact hl)
  refine ⟨hT, ln₁, ln₂, ((dFirst.fun_neg.fun_add dMid).fun_sub (dLast.const_mul (3 * (√3)⁻¹))).congr_deriv ?_⟩
  simp only [mul_zero, sub_zero, one_mul]
  rw [hm']
  rw [show 3 * (√3)⁻¹ * ((√(3 : ℝ) * T x - (√(3 : ℝ) * x) * ((2 * s + 1) * σ)) / (T x * (s ^ 2 - 2 * s + 4))) =
    3 * ((T x - x * ((2 * s + 1) * σ)) / (T x * (s ^ 2 - 2 * s + 4))) by field_simp, hl']
  simp only [div_eq_mul_inv, mul_inv, neg_mul] at sum ⊢
  rw [show (1 - x ^ 2) ^ (3⁻¹ : ℝ) = s by simp only [s, S, one_mul], ← sum]
  ring

/-- The four slopes in the rules with `c = -3 a d/b`, for `s³ = 1 - X ^ 2` and `B³ = 2`. -/
theorem cube_root_slopes_one_sub_sq {s X B σ : ℝ} (hs : s ^ 3 = 1 - X ^ 2) (hB : B ^ 3 = 2) (hσ : 3 * s ^ 2 * σ = -2 * X) (s0 : s ≠ 0) (h4 : s ^ 3 - 4 ≠ 0) :
    X ^ 2 + 3 * (1 - B * s) ^ 2 = -(s - B ^ 2) ^ 3 ∧ (1 + B * s) ^ 2 - X ^ 2 = s * (s ^ 2 + B ^ 2 * s + 2 * B) ∧
    s - B ^ 2 ≠ 0 ∧ s ^ 2 + B ^ 2 * s + 2 * B ≠ 0 ∧
    (-(B * σ) * X - (1 - B * s)) / (-(s - B ^ 2) ^ 3) = -(B * s + 1) / (3 * s ^ 2 * (s - B ^ 2)) ∧
    ((1 + B * s) - X * (B * σ)) / (s * (s ^ 2 + B ^ 2 * s + 2 * B)) = (B * s ^ 3 + 3 * s ^ 2 + 2 * B) / (3 * s ^ 3 * (s ^ 2 + B ^ 2 * s + 2 * B)) ∧
    -1 / (s ^ 3 - 4) + (B * s + 1) / (3 * s ^ 2 * (s - B ^ 2)) + 1 / (3 * s ^ 3) -
      (B * s ^ 3 + 3 * s ^ 2 + 2 * B) / (3 * s ^ 3 * (s ^ 2 + B ^ 2 * s + 2 * B)) = 2 * B ^ 2 / (s * (s ^ 3 - 4)) := by
  have f : (s - B ^ 2) * (s ^ 2 + B ^ 2 * s + 2 * B) = s ^ 3 - 4 := by linear_combination (-B * s - 2) * hB
  have f0 : (s - B ^ 2) * (s ^ 2 + B ^ 2 * s + 2 * B) ≠ 0 := by rw [f]; exact h4
  have n1 := left_ne_zero_of_mul f0
  have n2 := right_ne_zero_of_mul f0
  refine ⟨by linear_combination (1) * hs - (B ^ 3 - 3 * B * s + 2) * hB, by linear_combination (-1) * hs, n1, n2, ?_, ?_, ?_⟩
  · rw [div_eq_div_iff (neg_ne_zero.2 (pow_ne_zero 3 n1)) (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 s0)) n1)]
    linear_combination (2 * (B * s - 2)) * hs + (B ^ 4 * s + B ^ 3 - 3 * B ^ 2 * s ^ 2 - B * s + 3 * X * s ^ 2 * σ + 2) * hB + (-X * (B * s - 2)) * hσ
  · rw [div_eq_div_iff (mul_ne_zero s0 n2) (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 3 s0)) n2)]
    linear_combination (2 * s * (2 * B ^ 2 + B * s ^ 2 + 2 * s)) * hs + (s ^ 2 * (-3 * X * s ^ 2 * σ + 2 * s ^ 3 - 2)) * hB + (-X * s * (2 * B ^ 2 + B * s ^ 2 + 2 * s)) * hσ
  · have num : -3 * s ^ 3 + s * (B * s + 1) * (s ^ 2 + B ^ 2 * s + 2 * B) + (s ^ 3 - 4) - (B * s ^ 3 + 3 * s ^ 2 + 2 * B) * (s - B ^ 2) = 6 * B ^ 2 * s ^ 2 := by
      linear_combination (2 * (s + 1) * (s ^ 2 - s + 1)) * hB
    rw [← f] at num ⊢
    generalize s ^ 2 + B ^ 2 * s + 2 * B = G at *
    field_simp
    linear_combination num

/-- An unwrapped inverse tangent on the plane with the nonpositive horizontal axis removed. -/
theorem hasDerivAt_two_arctan_half_angle {N D : ℝ → ℝ} {N' D' x : ℝ}
    (hN : HasDerivAt N N' x) (hD : HasDerivAt D D' x)
    (h : N x ≠ 0 ∨ 0 < D x) :
    ∃ (r : ℝ), r = √(D x ^ 2 + N x ^ 2) ∧ 0 < r + D x ∧
      HasDerivAt (fun v => 2 * Real.arctan (N v * (√(D v ^ 2 + N v ^ 2) + D v)⁻¹))
        ((N' * D x - N x * D') / (D x ^ 2 + N x ^ 2)) x := by
  set d := D x
  set n := N x
  have p : 0 < d ^ 2 + n ^ 2 := by
    rcases h with h | h
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (sq_nonneg _)
  set r := √(d ^ 2 + n ^ 2) with er
  have r0 : 0 < r := Real.sqrt_pos.2 p
  have r2 : r ^ 2 = d ^ 2 + n ^ 2 := Real.sq_sqrt p.le
  have rd : 0 < r + d := by
    rcases h with h | h
    · have n0 := sq_pos_of_ne_zero h
      by_contra! bad
      have hh := mul_nonpos_of_nonpos_of_nonneg bad (show 0 ≤ r - d by linarith)
      nlinarith only [hh, r2, n0]
    · exact add_pos r0 h
  have hR := (((hD.fun_pow 2).fun_add (hN.fun_pow 2)).sqrt p.ne')
  have dR : HasDerivAt (fun v => √(D v ^ 2 + N v ^ 2) + D v)
      ((d * D' + n * N') / r + D') x := by
    refine (hR.fun_add hD).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    symm
    change (d * D' + n * N') / r + D' = (2 * d * D' + 2 * n * N') / (2 * r) + D'
    field_simp [r0.ne']
  have eq : (r + d) ^ 2 + n ^ 2 = 2 * r * (r + d) := by linear_combination -r2
  have q := hasDerivAt_arctan_quotient hN dR rd.ne' eq
  refine ⟨r, er, rd, (q.const_mul (2 : ℝ)).congr_deriv ?_⟩
  rw [← r2, Real.sqrt_sq r0.le]
  field_simp [r0.ne', rd.ne']
  linear_combination N' * r2

/-- Fuse the two inverse tangents into a quotient with nonzero denominator, even at `X = 0`. -/
theorem cube_root_one_sub_sq_antiderivative {x B : ℝ} (hB : B ^ 3 = 2) (hx : 0 < 1 - x ^ 2) :
    let S (v : ℝ) := (1 - v ^ 2) ^ (1 * 3⁻¹ : ℝ)
    let N (v : ℝ) := √3 * v * (2 - B * S v)
    let D (v : ℝ) := v ^ 2 - 3 * (1 - B * S v)
    let R (v : ℝ) := 1 + B * S v
    0 < √(D x ^ 2 + N x ^ 2) + D x ∧ (1 + x) * (1 - x)⁻¹ ≠ 0 ∧ (R x + x) * (R x - x)⁻¹ ≠ 0 ∧
      HasDerivAt (fun v => (√3)⁻¹ * (2 * Real.arctan (N v * (√(D v ^ 2 + N v ^ 2) + D v)⁻¹)) -
        3⁻¹ * (2⁻¹ * Real.log ((1 + v) * (1 - v)⁻¹)) +
        2⁻¹ * Real.log ((R v + v) * (R v - v)⁻¹))
        (2 * B ^ 2 / (S x * (x ^ 2 + 3))) x := by
  let S (v : ℝ) := (1 - v ^ 2) ^ (1 * 3⁻¹ : ℝ)
  let s := S x
  obtain ⟨hs, -, -, s0, -⟩ := rpow_thirds hx
  change s ^ 3 = 1 - x ^ 2 at hs
  change 0 < s at s0
  have dX := hasDerivAt_id' x
  have dZ : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-(2 * x)) x := by
    simpa using (dX.pow 2).const_sub 1
  let σ := (-(2 * x)) * (1 * 3⁻¹) * (1 - x ^ 2) ^ ((1 * 3⁻¹ : ℝ) - 1)
  have dS : HasDerivAt S σ x := dZ.rpow_const (.inl hx.ne')
  have hσ : 3 * s ^ 2 * σ = -(2 * x) := by
    dsimp only [σ]
    rw [Real.rpow_sub_one hx.ne']
    change 3 * s ^ 2 * (-(2 * x) * (1 * 3⁻¹) * (s / (1 - x ^ 2))) = _
    field_simp
    rw [hs]; ring
  have h4 : s ^ 3 - 4 ≠ 0 := by rw [hs]; nlinarith [sq_nonneg x]
  obtain ⟨e1, e2, n1, n2, d2, d4, sum⟩ := cube_root_slopes_one_sub_sq hs hB (by simpa only [neg_mul] using hσ) s0.ne' h4
  let N (v : ℝ) := √3 * v * (2 - B * S v)
  let D (v : ℝ) := v ^ 2 - 3 * (1 - B * S v)
  let R (v : ℝ) := 1 + B * S v
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have z3 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have Bs : 1 < B := by
    by_contra! h
    have q := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 1 + B + B ^ 2 by nlinarith [sq_nonneg (B + 1/2)])
    have eq : (1 - B) * (1 + B + B ^ 2) = -1 := by linear_combination -hB
    linarith
  have s1 : s ≤ 1 := by
    by_contra! h
    have q := mul_pos (sub_pos.2 h) (show 0 < s ^ 2 + s + 1 by positivity)
    nlinarith [sq_nonneg x]
  have Blt : B < 2 := by
    by_contra! h
    have q := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ B ^ 2 + 2 * B + 4 by positivity)
    have eq : (B - 2) * (B ^ 2 + 2 * B + 4) = -6 := by linear_combination hB
    linarith
  have hn : N x ≠ 0 ∨ 0 < D x := by
    by_cases h0 : x = 0
    · right
      have ss : s = 1 := by
        have hss : s ^ 3 = 1 := by simpa [h0] using hs
        nlinarith [mul_nonneg (sq_nonneg (s - 1)) s0.le, sq_nonneg (s - 1)]
      change 0 < x ^ 2 - 3 * (1 - B * s)
      rw [h0, ss]; linarith
    · left
      have h : B * s ≤ B := mul_le_of_le_one_right (by linarith) s1
      exact mul_ne_zero (mul_ne_zero z3 h0) (by change 2 - B * s ≠ 0; linarith)
  have dN : HasDerivAt N (√3 * (2 - B * s - x * (B * σ))) x := by
    refine (((dX.const_mul (√3 : ℝ)).fun_mul ((dS.const_mul B).const_sub 2))).congr_deriv ?_
    ring
  have dD : HasDerivAt D (2 * x + 3 * B * σ) x := by
    refine ((dX.fun_pow 2).fun_sub (((dS.const_mul B).const_sub 1).const_mul 3)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have eD : D x ^ 2 + N x ^ 2 = (x ^ 2 + 3) * (x ^ 2 + 3 * (1 - B * s) ^ 2) := by
    dsimp only [D, N]
    rw [mul_pow, mul_pow, h3]
    change _ = (x ^ 2 + 3) * (x ^ 2 + 3 * (1 - B * S x) ^ 2)
    ring
  obtain ⟨r, er, r0, H⟩ := hasDerivAt_two_arctan_half_angle dN dD hn
  have dR : HasDerivAt R (B * σ) x := (dS.const_mul B).const_add 1
  obtain ⟨ln₁, hlog1⟩ := hasDerivAt_half_log_abs_quotient dX (hasDerivAt_const x 1)
    (show (1 : ℝ) ^ 2 - x ^ 2 = 1 - x ^ 2 by norm_num) hx.ne'
  obtain ⟨ln₂, hlog2⟩ := hasDerivAt_half_log_abs_quotient dX dR e2 (mul_ne_zero s0.ne' n2)
  refine ⟨er ▸ r0, ln₁, ln₂, (((H.const_mul (√3)⁻¹).fun_sub (hlog1.const_mul (3⁻¹ : ℝ))).fun_add hlog2).congr_deriv ?_⟩
  rw [eD]
  simp only [one_mul, mul_zero, sub_zero, D, N, R]
  have pair : (√3)⁻¹ * ((√3 * (2 - B * s - x * (B * σ)) * (x ^ 2 - 3 * (1 - B * s)) -
      √3 * x * (2 - B * s) * (2 * x + 3 * B * σ)) /
      ((x ^ 2 + 3) * (x ^ 2 + 3 * (1 - B * s) ^ 2))) =
    -1 / (x ^ 2 + 3) + (-(B * σ) * x - (1 - B * s)) / (x ^ 2 + 3 * (1 - B * s) ^ 2) := by
    have h0 : x ^ 2 + 3 * (1 - B * s) ^ 2 ≠ 0 := by rw [e1]; exact neg_ne_zero.2 (pow_ne_zero _ n1)
    have h1 : x ^ 2 + 3 ≠ 0 := by positivity
    generalize hl : 1 - B * s = l at *
    rw [show 2 - B * s = 1 + l by rw [← hl]; ring]
    have h0' : l ^ 2 * 3 + x ^ 2 ≠ 0 := by convert h0 using 1; ring
    field_simp
    ring_nf
    field_simp [h0']
    ring
  rw [show (1 - x ^ 2) ^ (3⁻¹ : ℝ) = s by simp only [s, S, one_mul]]
  change (√3)⁻¹ * _ - _ + (1 + B * s - x * (B * σ)) / _ = _
  rw [pair, e1, d2, d4, ← hs]
  rw [show x ^ 2 + 3 = -(s ^ 3 - 4) by rw [hs]; ring]
  simp only [div_neg, div_eq_mul_inv, mul_inv, neg_mul, inv_neg] at sum ⊢
  linear_combination -sum

end OSR.Toolkit
