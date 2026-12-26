module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import OSR.Core.Calculus
import OSR.Toolkit.CubicBinomialSquareRoot
import OSR.Toolkit.MathlibImports

/-!
# Antiderivatives of `x / ((a + b x³) √(c + d x³))` over ℝ

For `a d = 4 b c`, and for `b² c² - 20 a b c d - 8 a² d² = 0` with the two binomials exchanged. The two printed terms whose arguments pass
`±1` at a point where the integrand is defined are combined into logarithms that are defined there.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus Filter Topology

/-- The derivative of `arctan`, with the slope as in the general statement. -/
theorem hasDerivAt_real_arctan_one_add_one_mul_sq (u : ℝ) : HasDerivAt Real.arctan (1 + 1 * u ^ 2)⁻¹ u := by
  simpa using Real.hasDerivAt_arctan u

/-- The logarithm that continues `arctanh` past `±1`. -/
theorem hasDerivAt_real_arctanh_logarithm (u : ℝ) (h : 1 + -1 * u ^ 2 ≠ 0) :
    HasDerivAt (fun z => 2⁻¹ * Real.log ((1 + z) * (1 + -1 * z)⁻¹)) (1 + -1 * u ^ 2)⁻¹ u := by
  have f : 1 + -1 * u ^ 2 = (1 + u) * (1 + -1 * u) := by ring
  rw [f] at h ⊢
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  have d2 : HasDerivAt (fun z : ℝ => 1 + -1 * z) (-1 * 1) u := ((hasDerivAt_id' u).const_mul (-1)).const_add 1
  refine ((((hasDerivAt_id' u).const_add 1).fun_mul (d2.fun_inv h2)).log (mul_ne_zero h1 (inv_ne_zero h2)) |>.const_mul 2⁻¹).congr_deriv ?_
  field_simp
  ring

/-- The derivative of the logarithms that replace `arctanh w - 3 arctanh ((1 - β y)/w)` for `w² = 1 + y³`, `y = κ x` and `β³ = 2`. -/
theorem hasDerivAt_cubic_square_root_four_logarithms {β κ w' t : ℝ} {w : ℝ → ℝ} (hβ : β ^ 3 = 2)
    (hw : HasDerivAt w w' t) (hw2 : w t ^ 2 = 1 + (κ * t) ^ 3) (hw' : 2 * w t * w' = 3 * κ ^ 3 * t ^ 2) (w0 : 0 < w t) :
    0 < (κ * t) ^ 2 - β ^ 2 * (κ * t) + 2 * β ∧ 0 < 1 + w t - β * (κ * t) ∧
    HasDerivAt (fun v => Real.log (1 + w v) + 3 * 2⁻¹ * Real.log ((κ * v) ^ 2 - β ^ 2 * (κ * v) + 2 * β) - 3 * Real.log (1 + w v - β * (κ * v)))
      (3 * κ * (2 * w t)⁻¹ * ((β ^ 2 + 2 * (κ * t) - β * (κ * t) ^ 2) * ((κ * t) ^ 2 - β ^ 2 * (κ * t) + 2 * β)⁻¹)) t := by
  have β0 : 0 < β := by
    by_contra h
    nlinarith [mul_nonneg (sq_nonneg β) (neg_nonneg.2 (not_lt.1 h))]
  have Q0 : 0 < (κ * t) ^ 2 - β ^ 2 * (κ * t) + 2 * β := by
    have : (κ * t) ^ 2 - β ^ 2 * (κ * t) + 2 * β = (κ * t - β ^ 2 * 2⁻¹) ^ 2 + 3 * 2⁻¹ * β := by linear_combination -(β * 4⁻¹) * hβ
    rw [this]; positivity
  have E0 : 0 < 1 + w t - β * (κ * t) := by
    by_contra h
    have h1 : 0 < κ * t := by
      by_contra h2
      nlinarith [mul_nonneg β0.le (neg_nonneg.2 (not_lt.1 h2))]
    have h3 : w t ^ 2 - (1 - β * (κ * t)) ^ 2 = κ * t * ((κ * t) ^ 2 - β ^ 2 * (κ * t) + 2 * β) := by linear_combination hw2
    nlinarith [mul_pos h1 Q0, mul_nonneg (show 0 ≤ β * (κ * t) - 1 - w t by linarith) (show 0 ≤ β * (κ * t) - 1 + w t by linarith)]
  have y' : HasDerivAt (fun v => κ * v) (κ * 1) t := (hasDerivAt_id' t).const_mul κ
  have dQ := ((y'.fun_pow 2).fun_sub (y'.const_mul (β ^ 2))).add_const (2 * β)
  have dE := (hw.const_add 1).fun_sub (y'.const_mul β)
  refine ⟨Q0, E0, ((((hw.const_add 1).log (by linarith)).fun_add ((dQ.log Q0.ne').const_mul (3 * 2⁻¹))).fun_sub ((dE.log E0.ne').const_mul 3)).congr_deriv ?_⟩
  have w1 : 1 + w t ≠ 0 := by linarith
  replace w0 := w0.ne'
  replace Q0 := Q0.ne'
  replace E0 := E0.ne'
  clear hw y' dQ dE β0
  generalize w t = w at *
  obtain ⟨y, hy⟩ : ∃ y, y = κ * t := ⟨_, rfl⟩
  have hw'' : w' = 3 * κ * y ^ 2 * (2 * w)⁻¹ := by rw [hy]; field_simp; linear_combination hw'
  rw [← hy] at hw2 Q0 E0 ⊢
  have S : y ^ 2 * (1 + w)⁻¹ - (3 * y ^ 2 - 2 * β * w) * (1 + w - β * y)⁻¹ =
      (β ^ 2 + 2 * y - β * y ^ 2 - w * (2 * y - β ^ 2)) * (y ^ 2 - β ^ 2 * y + 2 * β)⁻¹ := by
    have K : y ^ 2 * (1 + w - β * y) * (y ^ 2 - β ^ 2 * y + 2 * β) - (3 * y ^ 2 - 2 * β * w) * (1 + w) * (y ^ 2 - β ^ 2 * y + 2 * β) =
        (β ^ 2 + 2 * y - β * y ^ 2 - w * (2 * y - β ^ 2)) * (1 + w) * (1 + w - β * y) := by
      linear_combination (-y * β ^ 3 - w * β ^ 2 + y ^ 2 * β + 2 * w * y + β ^ 2 + 2 * y) * hw2
    generalize y ^ 2 - β ^ 2 * y + 2 * β = Q at *
    generalize 1 + w - β * y = E at *
    generalize 1 + w = V at *
    field_simp
    linear_combination K
  have S' : (β ^ 2 + 2 * y - β * y ^ 2) * (y ^ 2 - β ^ 2 * y + 2 * β)⁻¹ =
      y ^ 2 * (1 + w)⁻¹ - (3 * y ^ 2 - 2 * β * w) * (1 + w - β * y)⁻¹ + w * (2 * y - β ^ 2) * (y ^ 2 - β ^ 2 * y + 2 * β)⁻¹ := by rw [S]; ring
  rw [S', hw'']
  generalize y ^ 2 - β ^ 2 * y + 2 * β = Q at *
  generalize 1 + w - β * y = E at *
  generalize 1 + w = V at *
  clear S S' hw2 hw' hw''
  field_simp
  ring

/-- The derivative of the logarithms that replace the last two inverse tangents for `b² c² - 20 a b c d - 8 a² d² = 0`, for
`w² = σ (1 + y³)` and `p² = σ r`. -/
theorem hasDerivAt_cubic_square_root_twenty_logarithms {σ κ p q r w' t : ℝ} {w : ℝ → ℝ} (hσ : σ ^ 2 = 1) (hp : p ^ 2 = σ * r) (hr : r ^ 2 = 3) (hq : q ^ 2 = 2)
    (p0 : 0 < p) (q0 : 0 < q) (hw : HasDerivAt w w' t) (hw2 : w t ^ 2 = σ * (1 + (κ * t) ^ 3)) (hw' : 2 * w t * w' = 3 * σ * κ ^ 3 * t ^ 2) (w0 : 0 < w t) :
    1 + κ * t ≠ 0 ∧ 0 < q * w t + p * (1 + r - 2 * (κ * t)) ∧ 0 < q * w t - (1 - r) * p * (1 + κ * t) ∧ 0 < (κ * t) ^ 2 - (1 + r) * (κ * t) + (4 + 2 * r) ∧
    HasDerivAt (fun v => Real.log (1 + κ * v) + 4 * Real.log (q * w v + p * (1 + r - 2 * (κ * v))) - 2 * Real.log (q * w v - (1 - r) * p * (1 + κ * v)) -
        2 * Real.log ((κ * v) ^ 2 - (1 + r) * (κ * v) + (4 + 2 * r)))
      (p * κ * ((r + 3) * (κ * t) ^ 2 - (6 + 4 * r) * (κ * t) - (2 * r + 6)) * (q * w t * ((κ * t) ^ 2 - (1 + r) * (κ * t) + (4 + 2 * r)))⁻¹) t := by
  have p1 : 1 < p ^ 2 := by
    have : (p ^ 2) ^ 2 = 3 := by rw [hp, mul_pow, hσ, hr, one_mul]
    nlinarith [sq_nonneg p]
  have N0 : 0 < (κ * t) ^ 2 - (1 + r) * (κ * t) + (4 + 2 * r) := by
    have h : (κ * t) ^ 2 - (1 + r) * (κ * t) + (4 + 2 * r) = (κ * t - (1 + r) * 2⁻¹) ^ 2 + 3 * 4⁻¹ * (1 + r) ^ 2 := by linear_combination -hr
    have h1 : 1 + r ≠ 0 := fun h => by rw [show r = -1 by linarith] at hr; norm_num at hr
    rw [h]; positivity
  have r1 : -2 < r ∧ r < 2 := abs_lt.1 (abs_lt_of_sq_lt_sq (by rw [hr]; norm_num) (by norm_num))
  have y1 : 0 < σ * (1 + κ * t) := by
    have h : σ * (1 + κ * t) * ((κ * t) ^ 2 - κ * t + 1) = w t ^ 2 := by linear_combination -hw2
    have h1 : 0 < (κ * t) ^ 2 - κ * t + 1 := by nlinarith [sq_nonneg (κ * t - 1), sq_nonneg (κ * t)]
    exact pos_of_mul_pos_left (h ▸ pow_pos w0 2) h1.le
  have A0 : 0 < q * w t - (1 - r) * p * (1 + κ * t) := by
    have h : (1 - r) * p * (1 + κ * t) = -((p ^ 2 - σ) * p * (σ * (1 + κ * t))) := by rw [hp]; linear_combination -((1 - r) * p * (1 + κ * t)) * hσ
    have h1 : σ ≤ 1 := by nlinarith [sq_nonneg (σ - 1)]
    rw [h]
    have h2 : 0 < p ^ 2 - σ := by linarith
    have := mul_pos (mul_pos h2 p0) y1
    have := mul_pos q0 w0
    linarith
  have B0 : 0 < q * w t + p * (1 + r - 2 * (κ * t)) := by
    by_contra h
    have h1 := mul_pos q0 w0
    have h2 : 0 < 2 * (κ * t) - 1 - r := by
      by_contra h2
      nlinarith [mul_nonneg p0.le (neg_nonneg.2 (not_lt.1 h2))]
    have h3 : (q * w t) ^ 2 - (p * (1 + r - 2 * (κ * t))) ^ 2 = 2 * (σ * (κ * t + 1 - r)) * ((κ * t) ^ 2 - (1 + r) * (κ * t) + (4 + 2 * r)) := by
      linear_combination q ^ 2 * hw2 + σ * (1 + (κ * t) ^ 3) * hq - (1 + r - 2 * (κ * t)) ^ 2 * hp + σ * (-r + 2 * (κ * t) + 2) * hr
    have h4 : (q * w t) ^ 2 - (p * (1 + r - 2 * (κ * t))) ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg (show 0 ≤ p * (2 * (κ * t) - 1 - r) - q * w t by linarith) (show 0 ≤ p * (2 * (κ * t) - 1 - r) + q * w t by nlinarith [mul_pos p0 h2])]
    rw [h3] at h4
    have h5 : σ * (κ * t + 1 - r) ≤ 0 := by
      by_contra h5
      nlinarith [mul_pos (not_le.1 h5) N0]
    rcases mul_self_eq_one_iff.1 ((sq σ).symm.trans hσ) with rfl | rfl <;> nlinarith
  have y' : HasDerivAt (fun v => κ * v) (κ * 1) t := (hasDerivAt_id' t).const_mul κ
  have dw := hw.const_mul q
  have dB := dw.fun_add (((y'.const_mul 2).const_sub (1 + r)).const_mul p)
  have dA := dw.fun_sub ((y'.const_add 1).const_mul ((1 - r) * p))
  have dN := ((y'.fun_pow 2).fun_sub (y'.const_mul (1 + r))).add_const (4 + 2 * r)
  replace y1 : 1 + κ * t ≠ 0 := right_ne_zero_of_mul y1.ne'
  refine ⟨y1, B0, A0, N0, ((((y'.const_add 1).log y1).fun_add ((dB.log B0.ne').const_mul 4)).fun_sub ((dA.log A0.ne').const_mul 2)).fun_sub
    ((dN.log N0.ne').const_mul 2) |>.congr_deriv ?_⟩
  replace w0 := w0.ne'
  replace q0 := q0.ne'
  replace A0 := A0.ne'
  replace B0 := B0.ne'
  replace N0 := N0.ne'
  clear hw y' dw dB dA dN p0 p1 r1
  generalize w t = w at *
  obtain ⟨y, hy⟩ : ∃ y, y = κ * t := ⟨_, rfl⟩
  have hw'' : w' = 3 * σ * κ * y ^ 2 * (2 * w)⁻¹ := by rw [hy]; field_simp; linear_combination hw'
  rw [← hy] at hw2 y1 A0 B0 N0 ⊢
  have K : 2 * w * q * (q * w - (1 - r) * p * (1 + y)) * (q * w + p * (1 + r - 2 * y)) * (y ^ 2 - (1 + r) * y + (4 + 2 * r)) + 4 * (q * 3 * σ * y ^ 2 - 4 * p * w) * q * (1 + y) * (q * w - (1 - r) * p * (1 + y)) * (y ^ 2 - (1 + r) * y + (4 + 2 * r)) -
        2 * (q * 3 * σ * y ^ 2 - (1 - r) * p * 2 * w) * q * (1 + y) * (q * w + p * (1 + r - 2 * y)) * (y ^ 2 - (1 + r) * y + (4 + 2 * r)) - 4 * w * q * (2 * y - (1 + r)) * (1 + y) * (q * w - (1 - r) * p * (1 + y)) * (q * w + p * (1 + r - 2 * y)) =
      2 * p * ((r + 3) * y ^ 2 - (6 + 4 * r) * y - (2 * r + 6)) * (1 + y) * (q * w - (1 - r) * p * (1 + y)) * (q * w + p * (1 + r - 2 * y)) := by
    linear_combination (-12 * p * q ^ 2 * r * y ^ 3 + 6 * p * q ^ 2 * r ^ 2 * y ^ 2 - 6 * p * q ^ 2 * r * y ^ 2 + 8 * p * q ^ 2 * r ^ 2 * y + 2 * q ^ 3 * r * w * y - 6 * q ^ 3 * w * y ^ 2 - 36 * p * q ^ 2 * r * y + 8 * p * q ^ 2 * r ^ 2 + 24 * p * q ^ 2 * y ^ 2 + 8 * q ^ 3 * r * w - 6 * q ^ 3 * w * y - 12 * p * q ^ 2 * r - 48 * p * q ^ 2 * y + 12 * q ^ 3 * w - 36 * p * q ^ 2) * hw2 + (-6 * p * r ^ 2 * y ^ 5 * σ + 14 * p * r ^ 2 * y ^ 4 * σ - 4 * q * r * w * y ^ 4 * σ + 18 * p * r * y ^ 4 * σ + 38 * p * r ^ 2 * y ^ 3 * σ + 6 * p * y ^ 5 * σ + 14 * q * r * w * y ^ 3 * σ - 6 * q * w * y ^ 4 * σ + 24 * p * r * y ^ 3 * σ + 18 * p * r ^ 2 * y ^ 2 * σ - 48 * p * y ^ 4 * σ + 12 * q * r * w * y ^ 2 * σ + 30 * q * w * y ^ 3 * σ - 18 * p * r * y ^ 2 * σ + 8 * p * r ^ 2 * y * σ - 90 * p * y ^ 3 * σ + 2 * q * r * w * y * σ + 18 * q * w * y ^ 2 * σ - 36 * p * r * y * σ + 8 * p * r ^ 2 * σ - 48 * p * y ^ 2 * σ + 8 * q * r * w * σ - 6 * q * w * y * σ - 12 * p * r * σ - 48 * p * y * σ + 12 * q * w * σ - 36 * p * σ) * hq + (4 * p * r ^ 2 * y ^ 5 - 2 * p * r ^ 3 * y ^ 4 - 2 * q * r ^ 2 * w * y ^ 4 + 8 * p * r * y ^ 5 - 14 * p * r ^ 2 * y ^ 4 + 4 * p * r ^ 3 * y ^ 3 + 4 * q * r * w * y ^ 4 - 4 * q * r ^ 2 * w * y ^ 3 + 6 * q * r ^ 3 * w * y ^ 2 + 10 * p * r * y ^ 4 - 36 * p * r ^ 2 * y ^ 3 + 18 * p * r ^ 3 * y ^ 2 - 12 * p * y ^ 5 - 20 * q * r * w * y ^ 3 + 6 * q * r ^ 3 * w * y + 14 * q * w * y ^ 4 - 28 * p * r * y ^ 3 - 2 * p * r ^ 2 * y ^ 2 + 16 * p * r ^ 3 * y + 6 * p * y ^ 4 - 30 * q * r * w * y ^ 2 - 26 * q * r ^ 2 * w * y - 16 * q * w * y ^ 3 - 58 * p * r * y ^ 2 + 28 * p * r ^ 2 * y + 4 * p * r ^ 3 + 60 * p * y ^ 3 - 14 * q * r * w * y - 28 * q * r ^ 2 * w - 24 * q * w * y ^ 2 - 32 * p * r * y + 12 * p * r ^ 2 + 42 * p * y ^ 2 - 8 * q * r * w + 74 * q * w * y - 4 * p * r - 12 * p * y + 68 * q * w - 12 * p) * hp + (4 * p * r * y ^ 5 * σ - 2 * p * r ^ 2 * y ^ 4 * σ - 2 * q * r * w * y ^ 4 * σ - 14 * p * r * y ^ 4 * σ + 4 * p * r ^ 2 * y ^ 3 * σ - 4 * p * y ^ 5 * σ - 4 * q * r * w * y ^ 3 * σ + 6 * q * r ^ 2 * w * y ^ 2 * σ + 4 * q * w * y ^ 4 * σ - 36 * p * r * y ^ 3 * σ + 18 * p * r ^ 2 * y ^ 2 * σ + 32 * p * y ^ 4 * σ + 6 * q * r ^ 2 * w * y * σ - 20 * q * w * y ^ 3 * σ - 2 * p * r * y ^ 2 * σ + 16 * p * r ^ 2 * y * σ + 60 * p * y ^ 3 * σ - 26 * q * r * w * y * σ - 12 * q * w * y ^ 2 * σ + 28 * p * r * y * σ + 4 * p * r ^ 2 * σ + 32 * p * y ^ 2 * σ - 28 * q * r * w * σ + 4 * q * w * y * σ + 12 * p * r * σ + 32 * p * y * σ - 8 * q * w * σ + 24 * p * σ) * hr
  generalize y ^ 2 - (1 + r) * y + (4 + 2 * r) = N at *
  generalize q * w - (1 - r) * p * (1 + y) = A at *
  generalize q * w + p * (1 + r - 2 * y) = B at *
  generalize 1 + y = V at *
  rw [hw'']
  clear hw2 hw' hw''
  field_simp
  linear_combination κ * K

/-- `√(c + d x³)/s` for `s² = ε c`: its square, its slope and its sign. -/
theorem real_cubic_square_root_quotient {c d κ s ε t : ℝ} (hε : ε ^ 2 = 1) (s0 : 0 < s) (s2 : s ^ 2 = ε * c) (hκ : κ ^ 3 * c = d) (h : 0 < c + d * t ^ 3) :
    0 < √(c + d * t ^ 3) * s⁻¹ ∧ (√(c + d * t ^ 3) * s⁻¹) ^ 2 = ε * (1 + (κ * t) ^ 3) ∧
    ∃ w', HasDerivAt (fun v => √(c + d * v ^ 3) * s⁻¹) w' t ∧ 2 * (√(c + d * t ^ 3) * s⁻¹) * w' = 3 * ε * κ ^ 3 * t ^ 2 := by
  have S0 := Real.sqrt_pos.2 h
  have S2 := Real.sq_sqrt h.le
  have s1 := s0.ne'
  have e : c * (s ^ 2)⁻¹ = ε := by
    have c0 : ε * c ≠ 0 := s2 ▸ pow_ne_zero 2 s1
    rw [s2, ← div_eq_mul_inv, div_eq_iff c0]; linear_combination -c * hε
  refine ⟨by positivity, ?_, _, ((((hasDerivAt_pow 3 t).const_mul d).const_add c).sqrt h.ne').mul_const s⁻¹, ?_⟩
  · rw [mul_pow, S2, inv_pow, ← e, ← hκ]; ring
  · have := S0.ne'
    generalize √(c + d * t ^ 3) = S at *
    rw [← e, ← hκ]
    field_simp
    norm_num

/-- The slopes of the closed forms for `a d = 4 b c`, multiplied by their factor, are the integrand. -/
theorem cubic_square_root_four_slope {a b c d β κ s S w t : ℝ} (hβ : β ^ 3 = 2) (s0 : s ≠ 0) (S0 : S ≠ 0) (hw : w = S * s⁻¹) (hκ : κ ^ 3 * c = d) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0)
    (h : 4 * b * c = a * d) (n : a + b * t ^ 3 ≠ 0) :
    κ * (9 * β ^ 2 * b * s)⁻¹ * (9 * β ^ 2 * κ ^ 2 * t * (w * (4 + (κ * t) ^ 3))⁻¹) = t * ((a + b * t ^ 3) * S)⁻¹ := by
  have β0 : β ≠ 0 := fun h => by norm_num [h] at hβ
  have k0 : κ ≠ 0 := fun h => d0 (by rw [← hκ, h]; ring)
  have e : 4 + (κ * t) ^ 3 = κ ^ 3 * (a + b * t ^ 3) * b⁻¹ := by
    have : a * κ ^ 3 = 4 * b := mul_right_cancel₀ c0 (by linear_combination a * hκ - h)
    field_simp; linear_combination -this
  rw [e, hw]
  field_simp

/-- The slopes of the closed forms for `b² c² - 20 a b c d - 8 a² d² = 0`, multiplied by their factor, are the integrand. -/
theorem cubic_square_root_twenty_slope {a b c d κ q r s S w t : ℝ} (hq : q ^ 2 = 2) (hr : r ^ 2 = 3) (s0 : s ≠ 0) (S0 : S ≠ 0) (hw : w = S * s⁻¹) (hκ : κ ^ 3 * a = b) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (d0 : d ≠ 0) (h : 6 * (a * d) * r = b * c - 10 * (a * d)) (n : c + d * t ^ 3 ≠ 0) :
    -1 * κ * (2 - r) * (q * s * d)⁻¹ * (-(q * (2 + r) * κ ^ 2 * t * (w * ((κ * t) ^ 3 + (1 + r) ^ 3))⁻¹)) = t * ((c + d * t ^ 3) * S)⁻¹ := by
  have q0 : q ≠ 0 := fun h => by norm_num [h] at hq
  have k0 : κ ≠ 0 := fun h => b0 (by rw [← hκ, h]; ring)
  have e : (κ * t) ^ 3 + (1 + r) ^ 3 = κ ^ 3 * (c + d * t ^ 3) * d⁻¹ := by
    have : d * (10 + 6 * r) = κ ^ 3 * c := mul_right_cancel₀ a0 (by linear_combination h - c * hκ)
    field_simp; linear_combination this + d * (r + 3) * hr
  rw [e, hw]
  field_simp
  linear_combination -t * hr

/-- The antiderivative with real logarithms of `x / ((a + b x³) √(c + d x³))` for `a d = 4 b c` and `c > 0`. -/
theorem real_cubic_square_root_four_logarithms {a b c d β κ R s t : ℝ} (hβ : β ^ 3 = 2) (hR : R ^ 2 = 3) (s0 : 0 < s) (s2 : s ^ 2 = c) (hκ : κ ^ 3 * c = d) (b0 : b ≠ 0) (c0 : c ≠ 0)
    (d0 : d ≠ 0) (h : 4 * b * c = a * d) (h0 : 0 < c + d * t ^ 3) (n : a + b * t ^ 3 ≠ 0) :
    0 < √(c + d * t ^ 3) * s⁻¹ ∧ 0 < (κ * t) ^ 2 - β ^ 2 * (κ * t) + 2 * β ∧ 0 < 1 + √(c + d * t ^ 3) * s⁻¹ - β * (κ * t) ∧
    HasDerivAt (fun v => κ * (9 * β ^ 2 * b * s)⁻¹ * ((Real.log (1 + √(c + d * v ^ 3) * s⁻¹) + 3 * 2⁻¹ * Real.log ((κ * v) ^ 2 - β ^ 2 * (κ * v) + 2 * β) -
        3 * Real.log (1 + √(c + d * v ^ 3) * s⁻¹ - β * (κ * v))) +
        (1 * R * Real.arctan (√(c + d * v ^ 3) * s⁻¹ * R⁻¹) - R * Real.arctan (R * (1 + β * (κ * v)) * (√(c + d * v ^ 3) * s⁻¹)⁻¹))))
      (t * ((a + b * t ^ 3) * √(c + d * t ^ 3))⁻¹) t := by
  obtain ⟨w0, w2, w', hw, hw'⟩ := real_cubic_square_root_quotient (ε := 1) (by norm_num) s0 (by rw [s2, one_mul]) hκ h0
  obtain ⟨Q0, E0, D1⟩ := hasDerivAt_cubic_square_root_four_logarithms (κ := κ) hβ hw (by rw [w2, one_mul]) (by rw [hw', mul_one]) w0
  obtain ⟨P0, -, D2⟩ := hasDerivAt_cubic_square_root_four_first_terms (U := {0}ᶜ) (ε := 1) (κ := κ) (by simp) (fun u _ => hasDerivAt_real_arctan_one_add_one_mul_sq u)
    (by norm_num) hβ hR hw w2 hw' w0.ne' (by rw [Set.mem_compl_singleton_iff]; positivity) (by rw [Set.mem_compl_singleton_iff]; positivity)
  refine ⟨w0, Q0, E0, ((D1.fun_add D2).const_mul _).congr_deriv ?_⟩
  rw [← cubic_square_root_four_slope hβ s0.ne' (Real.sqrt_pos.2 h0).ne' rfl hκ b0 c0 d0 h n]
  have f : 4 + (κ * t) ^ 3 = (κ * t + β ^ 2) * ((κ * t) ^ 2 - β ^ 2 * (κ * t) + 2 * β) := by linear_combination (κ * t * β - 2) * hβ
  rw [f]
  have := Q0.ne'
  have := w0.ne'
  generalize √(c + d * t ^ 3) * s⁻¹ = w at *
  generalize (κ * t) ^ 2 - β ^ 2 * (κ * t) + 2 * β = Q at *
  congr 1
  field_simp
  ring

/-- The antiderivative with real logarithms of `x / ((a + b x³) √(c + d x³))` for `a d = 4 b c` and `c < 0`. -/
theorem real_cubic_square_root_four_arctan_logarithms {a b c d β κ R s t : ℝ} (hβ : β ^ 3 = 2) (hR : R ^ 2 = 3) (s0 : 0 < s) (s2 : s ^ 2 = -c) (hκ : κ ^ 3 * c = d) (b0 : b ≠ 0) (c0 : c ≠ 0)
    (d0 : d ≠ 0) (h : 4 * b * c = a * d) (h0 : 0 < c + d * t ^ 3) (n : a + b * t ^ 3 ≠ 0) :
    0 < √(c + d * t ^ 3) * s⁻¹ ∧ 1 + -1 * (√(c + d * t ^ 3) * s⁻¹ * R⁻¹) ^ 2 ≠ 0 ∧ 1 + -1 * (R * (1 + β * (κ * t)) * (√(c + d * t ^ 3) * s⁻¹)⁻¹) ^ 2 ≠ 0 ∧
    HasDerivAt (fun v => κ * (9 * β ^ 2 * b * s)⁻¹ * (-1 * Real.arctan (√(c + d * v ^ 3) * s⁻¹) + -1 * R * (2⁻¹ * Real.log ((1 + √(c + d * v ^ 3) * s⁻¹ * R⁻¹) * (1 + -1 * (√(c + d * v ^ 3) * s⁻¹ * R⁻¹))⁻¹)) -
        R * (2⁻¹ * Real.log ((1 + R * (1 + β * (κ * v)) * (√(c + d * v ^ 3) * s⁻¹)⁻¹) * (1 + -1 * (R * (1 + β * (κ * v)) * (√(c + d * v ^ 3) * s⁻¹)⁻¹))⁻¹)) -
        3 * Real.arctan ((1 - β * (κ * v)) * (√(c + d * v ^ 3) * s⁻¹)⁻¹)))
      (t * ((a + b * t ^ 3) * √(c + d * t ^ 3))⁻¹) t := by
  obtain ⟨w0, w2, w', hw, hw'⟩ := real_cubic_square_root_quotient (ε := -1) (by norm_num) s0 (by rw [s2]; ring) hκ h0
  have m : 4 + (κ * t) ^ 3 ≠ 0 := fun e => n (mul_left_cancel₀ d0 (by linear_combination b * c * e - h - b * t ^ 3 * hκ))
  obtain ⟨-, f2, f3, -⟩ := cubic_square_root_four_squares (ε := -1) (by norm_num) hβ hR w2
  have f : 4 + (κ * t) ^ 3 = (κ * t + β ^ 2) * ((κ * t) ^ 2 - β ^ 2 * (κ * t) + 2 * β) := by linear_combination (κ * t * β - 2) * hβ
  have h2 : 1 + -1 * (√(c + d * t ^ 3) * s⁻¹ * R⁻¹) ^ 2 ≠ 0 := by rw [f2]; exact mul_ne_zero m (by norm_num)
  have h3 : 1 + -1 * (R * (1 + β * (κ * t)) * (√(c + d * t ^ 3) * s⁻¹)⁻¹) ^ 2 ≠ 0 := fun e =>
    mul_ne_zero (show (-1 : ℝ) ≠ 0 by norm_num) (pow_ne_zero 3 (left_ne_zero_of_mul (f ▸ m))) (by
      rw [← f3]; have := w0.ne'; generalize √(c + d * t ^ 3) * s⁻¹ = w at *; field_simp at e; linear_combination e)
  refine ⟨w0, h2, h3, ((hasDerivAt_cubic_square_root_four (U := {0}ᶜ) (ε := -1) (κ := κ) (by simp) (fun u hu => hasDerivAt_real_arctanh_logarithm u hu)
    (fun u _ => by simpa using Real.hasDerivAt_arctan u) (by norm_num) hβ hR hw w2 hw' w0.ne' ?_ h2 h3 ?_).const_mul _).congr_deriv ?_⟩
  · rw [Set.mem_compl_singleton_iff, neg_neg]; positivity
  · rw [Set.mem_compl_singleton_iff, neg_neg]; positivity
  · exact cubic_square_root_four_slope hβ s0.ne' (Real.sqrt_pos.2 h0).ne' rfl hκ b0 c0 d0 h n

/-- The antiderivative with real logarithms of `x / ((c + d x³) √(a + b x³))` for `b² c² - 20 a b c d - 8 a² d² = 0`, where `a` and
`r = (b c - 10 a d)/(6 a d)` have the same sign `σ`. -/
theorem real_cubic_square_root_twenty_logarithms {a b c d κ p q r s σ t : ℝ} (hσ : σ ^ 2 = 1) (hp : p ^ 2 = σ * r) (hr : r ^ 2 = 3) (hq : q ^ 2 = 2) (p0 : 0 < p) (q0 : 0 < q)
    (s0 : 0 < s) (s2 : s ^ 2 = σ * a) (hκ : κ ^ 3 * a = b) (a0 : a ≠ 0) (b0 : b ≠ 0) (d0 : d ≠ 0) (h : 6 * (a * d) * r = b * c - 10 * (a * d)) (h0 : 0 < a + b * t ^ 3) (n : c + d * t ^ 3 ≠ 0) :
    0 < √(a + b * t ^ 3) * s⁻¹ ∧ 1 + κ * t ≠ 0 ∧ 0 < q * (√(a + b * t ^ 3) * s⁻¹) + p * (1 + r - 2 * (κ * t)) ∧ 0 < q * (√(a + b * t ^ 3) * s⁻¹) - (1 - r) * p * (1 + κ * t) ∧
    0 < (κ * t) ^ 2 - (1 + r) * (κ * t) + (4 + 2 * r) ∧
    HasDerivAt (fun v => -1 * κ * (2 - r) * (q * s * d)⁻¹ * ((1 * (3 * p ^ 3)⁻¹ * Real.arctan ((1 - r) * (√(a + b * v ^ 3) * s⁻¹) * (q * p ^ 3)⁻¹) +
        σ * (2 * p ^ 3)⁻¹ * Real.arctan (p * (1 + r) * (1 + κ * v) * (q * (√(a + b * v ^ 3) * s⁻¹))⁻¹)) + (12 * p)⁻¹ * (Real.log (1 + κ * v) +
        4 * Real.log (q * (√(a + b * v ^ 3) * s⁻¹) + p * (1 + r - 2 * (κ * v))) - 2 * Real.log (q * (√(a + b * v ^ 3) * s⁻¹) - (1 - r) * p * (1 + κ * v)) -
        2 * Real.log ((κ * v) ^ 2 - (1 + r) * (κ * v) + (4 + 2 * r)))))
      (t * ((c + d * t ^ 3) * √(a + b * t ^ 3))⁻¹) t := by
  obtain ⟨w0, w2, w', hw, hw'⟩ := real_cubic_square_root_quotient hσ s0 s2 hκ h0
  obtain ⟨y0, B0, A0, N0, D1⟩ := hasDerivAt_cubic_square_root_twenty_logarithms (κ := κ) hσ hp hr hq p0 q0 hw w2 hw' w0
  have σσ : σ * σ = 1 := by rw [← sq, hσ]
  obtain ⟨P0, -, D2⟩ := hasDerivAt_cubic_square_root_twenty_first_terms (U := {0}ᶜ) (κ := κ) (F := Real.arctan) (by simp)
    (fun u _ => by rw [σσ]; exact hasDerivAt_real_arctan_one_add_one_mul_sq u) hσ hσ hp hr hq hw w2 hw' w0.ne' (by rw [σσ, Set.mem_compl_singleton_iff]; positivity)
    (by rw [σσ, Set.mem_compl_singleton_iff]; positivity)
  rw [σσ] at D2
  refine ⟨w0, y0, B0, A0, N0, ((D2.fun_add (D1.const_mul _)).const_mul _).congr_deriv ?_⟩
  rw [← cubic_square_root_twenty_slope hq hr s0.ne' (Real.sqrt_pos.2 h0).ne' rfl hκ a0 b0 d0 h n]
  have f : (κ * t) ^ 3 + (1 + r) ^ 3 = (κ * t + 1 + r) * ((κ * t) ^ 2 - (1 + r) * (κ * t) + (4 + 2 * r)) := by linear_combination (κ * t + 1 + r) * hr
  have K : -(6 * (1 + r)) * (κ * t) ^ 2 - (1 + r) * r * (κ * t + 1 - r) * ((κ * t) ^ 2 - (1 + r) * (κ * t) + (4 + 2 * r)) +
      ((r + 3) * (κ * t) ^ 2 - (6 + 4 * r) * (κ * t) - (2 * r + 6)) * (κ * t + 1 + r) = -24 * (2 + r) * (κ * t) := by
    generalize κ * t = y
    linear_combination (2 * r * y ^ 2 - r ^ 2 * y - y ^ 3 - 3 * r * y + 2 * r ^ 2 + 3 * y ^ 2 + 4 * r - 12 * y + 2) * hr
  rw [f]
  have := N0.ne'
  have := w0.ne'
  have := p0.ne'
  have := q0.ne'
  generalize √(a + b * t ^ 3) * s⁻¹ = w at *
  generalize (κ * t) ^ 2 - (1 + r) * (κ * t) + (4 + 2 * r) = N at *
  generalize (r + 3) * (κ * t) ^ 2 - (6 + 4 * r) * (κ * t) - (2 * r + 6) = X at *
  congr 1
  field_simp
  linear_combination 12 * κ * K + 144 * (2 + r) * κ ^ 2 * t * hq

/-- The antiderivative with real logarithms of `x / ((c + d x³) √(a + b x³))` for `b² c² - 20 a b c d - 8 a² d² = 0`, where
`r = (b c - 10 a d)/(6 a d)` has the sign `σ` and `a` the opposite sign. -/
theorem real_cubic_square_root_twenty_arctan_logarithms {a b c d κ p q r s σ t : ℝ} (hσ : σ ^ 2 = 1) (hp : p ^ 2 = σ * r) (hr : r ^ 2 = 3) (hq : q ^ 2 = 2) (q0 : 0 < q)
    (s0 : 0 < s) (s2 : s ^ 2 = -σ * a) (hκ : κ ^ 3 * a = b) (a0 : a ≠ 0) (b0 : b ≠ 0) (d0 : d ≠ 0) (h : 6 * (a * d) * r = b * c - 10 * (a * d)) (h0 : 0 < a + b * t ^ 3) (n : c + d * t ^ 3 ≠ 0) :
    0 < √(a + b * t ^ 3) * s⁻¹ ∧ 1 + -1 * ((1 - r) * (√(a + b * t ^ 3) * s⁻¹) * (q * p ^ 3)⁻¹) ^ 2 ≠ 0 ∧
    1 + -1 * (p * (1 + r) * (1 + κ * t) * (q * (√(a + b * t ^ 3) * s⁻¹))⁻¹) ^ 2 ≠ 0 ∧
    HasDerivAt (fun v => -1 * κ * (2 - r) * (q * s * d)⁻¹ * (-1 * (3 * p ^ 3)⁻¹ * (2⁻¹ * Real.log ((1 + (1 - r) * (√(a + b * v ^ 3) * s⁻¹) * (q * p ^ 3)⁻¹) * (1 + -1 * ((1 - r) * (√(a + b * v ^ 3) * s⁻¹) * (q * p ^ 3)⁻¹))⁻¹)) +
        σ * (2 * p ^ 3)⁻¹ * (2⁻¹ * Real.log ((1 + p * (1 + r) * (1 + κ * v) * (q * (√(a + b * v ^ 3) * s⁻¹))⁻¹) * (1 + -1 * (p * (1 + r) * (1 + κ * v) * (q * (√(a + b * v ^ 3) * s⁻¹))⁻¹))⁻¹)) +
        (6 * p)⁻¹ * Real.arctan ((1 - r) * p * (1 + κ * v) * (q * (√(a + b * v ^ 3) * s⁻¹))⁻¹) + (3 * p)⁻¹ * Real.arctan (p * (1 + r - 2 * (κ * v)) * (q * (√(a + b * v ^ 3) * s⁻¹))⁻¹)))
      (t * ((c + d * t ^ 3) * √(a + b * t ^ 3))⁻¹) t := by
  have hε : (-σ) ^ 2 = 1 := by rw [neg_sq, hσ]
  have εσ : -σ * σ = -1 := by rw [neg_mul, ← sq, hσ]
  obtain ⟨w0, w2, w', hw, hw'⟩ := real_cubic_square_root_quotient hε s0 s2 hκ h0
  have m : (κ * t) ^ 3 + (1 + r) ^ 3 ≠ 0 := fun e => n (mul_left_cancel₀ b0 (by linear_combination a * d * e - a * d * (r + 3) * hr - h - d * t ^ 3 * hκ))
  obtain ⟨f1, f2, -, -⟩ := cubic_square_root_twenty_squares hε hσ hp hr hq w2
  have f : (κ * t) ^ 3 + (1 + r) ^ 3 = (κ * t + 1 + r) * ((κ * t) ^ 2 - (1 + r) * (κ * t) + (4 + 2 * r)) := by linear_combination (κ * t + 1 + r) * hr
  rw [f] at m
  rw [εσ] at f1 f2
  have r3 : (2 * r - 3) * 9⁻¹ ≠ 0 := mul_ne_zero (fun e => by nlinarith) (by norm_num)
  have y1 : 1 + κ * t ≠ 0 := fun e => (pow_pos w0 2).ne' (by rw [w2]; linear_combination -σ * ((κ * t) ^ 2 - κ * t + 1) * e)
  have h1 : 1 + -1 * ((1 - r) * (√(a + b * t ^ 3) * s⁻¹) * (q * p ^ 3)⁻¹) ^ 2 ≠ 0 := by rw [f1]; exact mul_ne_zero r3 m
  have h2 : 1 + -1 * (p * (1 + r) * (1 + κ * t) * (q * (√(a + b * t ^ 3) * s⁻¹))⁻¹) ^ 2 ≠ 0 := fun e =>
    mul_ne_zero (mul_ne_zero two_ne_zero (neg_ne_zero.2 (fun e : σ = 0 => by norm_num [e] at hσ))) (mul_ne_zero y1 (pow_ne_zero 2 (left_ne_zero_of_mul m))) (by
      rw [← f2]; have := w0.ne'; have := q0.ne'; generalize √(a + b * t ^ 3) * s⁻¹ = w at *; field_simp at e; linear_combination e)
  have D := hasDerivAt_cubic_square_root_twenty (U := {0}ᶜ) (ε := -σ) (κ := κ) (F := fun z => 2⁻¹ * Real.log ((1 + z) * (1 + -1 * z)⁻¹)) (G := Real.arctan) (by simp)
    (fun u hu => by rw [εσ] at hu ⊢; exact hasDerivAt_real_arctanh_logarithm u hu)
    (fun u _ => by rw [εσ]; simpa using Real.hasDerivAt_arctan u) hε hσ hp hr hq hw w2 hw' w0.ne' (by rw [εσ]; exact h1) (by rw [εσ]; exact h2)
    (by rw [Set.mem_compl_singleton_iff, εσ, neg_neg]; positivity) (by rw [Set.mem_compl_singleton_iff, εσ, neg_neg]; positivity)
  rw [εσ] at D
  exact ⟨w0, h1, h2, (D.const_mul _).congr_deriv (cubic_square_root_twenty_slope hq hr s0.ne' (Real.sqrt_pos.2 h0).ne' rfl hκ a0 b0 d0 h n)⟩

end OSR.Toolkit
