module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # A quadratic quotient on the square root of a palindromic quartic

The numerator of the integrand vanishes at `x=±1`. The substitution's
quadratic denominator `Q` and the quartic `P` have matching coefficients.
Computing the square of the inverse-function argument gives a factor `Δ Q²`.
When `Δ=0`, the quartic is a square and the primitive uses a rational log. -/

namespace OSR.Toolkit

section Algebra

variable {K : Type*} [CommRing K]

def palindromicQ (a b x : K) : K := a * (1 + x ^ 2) + b * x

def palindromicW (a b x : K) : K := 2 * a * (1 + x ^ 2) + b * x

def palindromicP (a b k x : K) : K := palindromicQ a b x * (1 + x ^ 2) - k * x ^ 2

def palindromicV (a b k x : K) : K := b * palindromicQ a b x + 2 * a * k * x

def palindromicDelta (a b k : K) : K := b ^ 2 + 4 * a * k

def palindromicP' (a b k x : K) : K := 4 * a * x ^ 3 + 3 * b * x ^ 2 + 2 * (2 * a - k) * x + b

theorem palindromic_v_sq (a b k x : K) :
    palindromicV a b k x ^ 2 + 4 * a ^ 2 * k * palindromicP a b k x =
      palindromicDelta a b k * palindromicQ a b x ^ 2 := by
  unfold palindromicV palindromicP palindromicQ palindromicDelta
  ring

theorem palindromic_w_sq (a b k x : K) :
    palindromicW a b x ^ 2 = 4 * a * palindromicP a b k x + palindromicDelta a b k * x ^ 2 := by
  unfold palindromicW palindromicP palindromicQ palindromicDelta
  ring

end Algebra

def palindromicS {K : Type*} [Field K] (a b k : K) (root : K → K) (x : K) : K :=
  palindromicV a b k x / (2 * a * root x)

section Derivative

variable {K : Type*} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
theorem hasDerivAt_palindromic_p (a b k x : K) :
    HasDerivAt (palindromicP a b k) (palindromicP' a b k x) x := by
  have h : palindromicP a b k = fun x => a * x ^ 4 + b * x ^ 3 + (2 * a - k) * x ^ 2 + b * x + a := by
    funext x
    unfold palindromicP palindromicQ
    ring
  rw [h]
  have d := hasDerivAt_id' x
  refine (((((d.pow 4).const_mul a).add ((d.pow 3).const_mul b)).add ((d.pow 2).const_mul (2 * a - k))).add
    (d.const_mul b)).add_const a |>.congr_deriv ?_
  unfold palindromicP'
  ring


theorem palindromic_s_sq_add (a b k x : K) (root : K → K) (ha : a ≠ 0) (hr : root x ≠ 0)
    (hP : root x ^ 2 = palindromicP a b k x) :
    palindromicS a b k root x ^ 2 + k =
      palindromicDelta a b k * palindromicQ a b x ^ 2 / (4 * a ^ 2 * root x ^ 2) := by
  unfold palindromicS
  have h := palindromic_v_sq a b k x
  rw [← hP] at h
  field_simp
  linear_combination 4 * h

theorem hasDerivAt_palindromic_s {a b k x : K} {root : K → K} (ha : a ≠ 0) (hr : root x ≠ 0)
    (hP : root x ^ 2 = palindromicP a b k x)
    (droot : HasDerivAt root (palindromicP' a b k x / (2 * root x)) x) :
    HasDerivAt (palindromicS a b k root)
      (palindromicDelta a b k * (1 - x ^ 2) * palindromicQ a b x / (4 * a * root x ^ 3)) x := by
  have d := hasDerivAt_id' x
  have dQ := (((d.pow 2).const_add 1).const_mul a).add (d.const_mul b)
  have dV := (dQ.const_mul b).add (d.const_mul (2 * a * k))
  have hden : 2 * a * root x ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) hr
  refine (dV.div (droot.const_mul (2 * a)) hden).congr_deriv ?_
  simp only [mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change ((b * (a * (2 * x) + b) + 2 * a * k) * (2 * a * root x) -
    palindromicV a b k x * (2 * a * (palindromicP' a b k x / (2 * root x)))) / (2 * a * root x) ^ 2 = _
  set R := root x
  field_simp
  have hv : 2 * (b * (a * (2 * x) + b) + 2 * a * k) * palindromicP a b k x -
      palindromicV a b k x * palindromicP' a b k x = palindromicDelta a b k * (1 - x ^ 2) * palindromicQ a b x := by
    unfold palindromicV palindromicP palindromicP' palindromicDelta palindromicQ
    ring
  linear_combination 4 * hv +
    8 * (b * (a * (2 * x) + b) + 2 * a * k) * hP

/-- The two logarithm factors are nonzero in the nondegenerate case. -/
theorem palindromic_s_factors {a b k r x : K} {root : K → K} (ha : a ≠ 0) (hr : root x ≠ 0)
    (hP : root x ^ 2 = palindromicP a b k x) (hk : r ^ 2 = -k)
    (hΔ : palindromicDelta a b k ≠ 0) (hQ : palindromicQ a b x ≠ 0) :
    (palindromicS a b k root x - r) * (palindromicS a b k root x + r) =
      palindromicDelta a b k * palindromicQ a b x ^ 2 / (4 * a ^ 2 * root x ^ 2) ∧
    palindromicS a b k root x - r ≠ 0 ∧ palindromicS a b k root x + r ≠ 0 := by
  have h := palindromic_s_sq_add a b k x root ha hr hP
  have H : (palindromicS a b k root x - r) * (palindromicS a b k root x + r) =
      palindromicDelta a b k * palindromicQ a b x ^ 2 / (4 * a ^ 2 * root x ^ 2) := by
    linear_combination h - hk
  have hn := div_ne_zero (mul_ne_zero hΔ (pow_ne_zero 2 hQ))
    (mul_ne_zero (mul_ne_zero (by norm_num : (4 : K) ≠ 0) (pow_ne_zero 2 ha)) (pow_ne_zero 2 hr))
  exact ⟨H, left_ne_zero_of_mul (H ▸ hn), right_ne_zero_of_mul (H ▸ hn)⟩

private theorem palindromic_primitive_identity {a b k x : K} {root : K → K} (ha : a ≠ 0) (hr : root x ≠ 0)
    (hP : root x ^ 2 = palindromicP a b k x) (hΔ : palindromicDelta a b k ≠ 0) (hQ : palindromicQ a b x ≠ 0) :
    (palindromicDelta a b k * (1 - x ^ 2) * palindromicQ a b x / (4 * a * root x ^ 3)) /
      (palindromicS a b k root x ^ 2 + k) = a * (1 - x ^ 2) / (palindromicQ a b x * root x) := by
  rw [palindromic_s_sq_add a b k x root ha hr hP]
  field_simp

end Derivative

theorem hasDerivAt_palindromic_arctan {a b k q x : ℝ} {root : ℝ → ℝ} (ha : a ≠ 0) (hr : root x ≠ 0)
    (hP : root x ^ 2 = palindromicP a b k x) (hq : q ^ 2 = k) (hq0 : q ≠ 0)
    (hQ : palindromicQ a b x ≠ 0)
    (droot : HasDerivAt root (palindromicP' a b k x / (2 * root x)) x) :
    HasDerivAt (fun y => Real.arctan (palindromicS a b k root y / q) / q)
      (a * (1 - x ^ 2) / (palindromicQ a b x * root x)) x := by
  have d := hasDerivAt_palindromic_s ha hr hP droot
  have hΔ : palindromicDelta a b k ≠ 0 := by
    intro h0
    have h := palindromic_s_sq_add a b k x root ha hr hP
    rw [h0, zero_mul, zero_div, ← hq] at h
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hq0)).ne' h
  refine (((d.div_const q).arctan).div_const q).congr_deriv ?_
  simp only [one_div, inv_mul_eq_div]
  rw [show 1 + (palindromicS a b k root x / q) ^ 2 =
      (palindromicS a b k root x ^ 2 + k) / q ^ 2 by rw [← hq, div_pow, add_div, div_self (pow_ne_zero _ hq0), add_comm]]
  rw [← palindromic_primitive_identity ha hr hP hΔ hQ]
  set T := palindromicS a b k root x
  set dT := palindromicDelta a b k * (1 - x ^ 2) * palindromicQ a b x / (4 * a * root x ^ 3)
  have hn : T ^ 2 + k ≠ 0 := by rw [← hq]; positivity
  field_simp

theorem hasDerivAt_palindromic_log_real {a b k r x : ℝ} {root : ℝ → ℝ} (ha : a ≠ 0) (hr : root x ≠ 0)
    (hP : root x ^ 2 = palindromicP a b k x) (hk : r ^ 2 = -k) (hr0 : r ≠ 0)
    (hΔ : palindromicDelta a b k ≠ 0) (hQ : palindromicQ a b x ≠ 0)
    (droot : HasDerivAt root (palindromicP' a b k x / (2 * root x)) x) :
    HasDerivAt (fun y => (Real.log (palindromicS a b k root y - r) - Real.log (palindromicS a b k root y + r)) / (2 * r))
      (a * (1 - x ^ 2) / (palindromicQ a b x * root x)) x := by
  obtain ⟨_, hm, hp⟩ := palindromic_s_factors ha hr hP hk hΔ hQ
  have d := hasDerivAt_palindromic_s ha hr hP droot
  refine ((((d.sub_const r).log hm).sub ((d.add_const r).log hp)).div_const (2 * r)).congr_deriv ?_
  rw [← palindromic_primitive_identity ha hr hP hΔ hQ]
  set T := palindromicS a b k root x
  set dT := palindromicDelta a b k * (1 - x ^ 2) * palindromicQ a b x / (4 * a * root x ^ 3)
  rw [show T ^ 2 + k = (T - r) * (T + r) by linear_combination hk]
  field_simp
  ring

def palindromicLogRatio {K : Type*} [Field K] (a b k r : K) (root : K → K) (x : K) : K :=
  (palindromicS a b k root x - r) / (palindromicS a b k root x + r)

theorem hasDerivAt_palindromic_ratio {K : Type*} [NontriviallyNormedField K] [CharZero K]
    {a b k r x : K} {root : K → K} (ha : a ≠ 0) (hr : root x ≠ 0)
    (hP : root x ^ 2 = palindromicP a b k x) (hk : r ^ 2 = -k)
    (hΔ : palindromicDelta a b k ≠ 0) (hQ : palindromicQ a b x ≠ 0)
    (droot : HasDerivAt root (palindromicP' a b k x / (2 * root x)) x) :
    HasDerivAt (palindromicLogRatio a b k r root)
      (2 * r * (a * (1 - x ^ 2) / (palindromicQ a b x * root x)) * palindromicLogRatio a b k r root x) x := by
  obtain ⟨_, hm, hp⟩ := palindromic_s_factors ha hr hP hk hΔ hQ
  have d := hasDerivAt_palindromic_s ha hr hP droot
  refine ((d.sub_const r).div (d.add_const r) hp).congr_deriv ?_
  rw [← palindromic_primitive_identity ha hr hP hΔ hQ]
  unfold palindromicLogRatio
  set T := palindromicS a b k root x
  set dT := palindromicDelta a b k * (1 - x ^ 2) * palindromicQ a b x / (4 * a * root x ^ 3)
  rw [show T ^ 2 + k = (T - r) * (T + r) by linear_combination hk]
  field_simp
  ring

theorem hasDerivAt_palindromic_log_complex {a b k r σ x : ℂ} {root : ℂ → ℂ} (ha : a ≠ 0) (hr : root x ≠ 0)
    (hP : root x ^ 2 = palindromicP a b k x) (hk : r ^ 2 = -k) (hr0 : r ≠ 0)
    (hΔ : palindromicDelta a b k ≠ 0) (hQ : palindromicQ a b x ≠ 0)
    (droot : HasDerivAt root (palindromicP' a b k x / (2 * root x)) x)
    (hcut : σ * palindromicLogRatio a b k r root x ∈ Complex.slitPlane) :
    HasDerivAt (fun y => Complex.log (σ * palindromicLogRatio a b k r root y) / (2 * r))
      (a * (1 - x ^ 2) / (palindromicQ a b x * root x)) x := by
  have d := (hasDerivAt_palindromic_ratio ha hr hP hk hΔ hQ droot).const_mul σ
  refine ((d.clog hcut).div_const (2 * r)).congr_deriv ?_
  set T := palindromicLogRatio a b k r root x
  set G := a * (1 - x ^ 2) / (palindromicQ a b x * root x)
  have hn := Complex.slitPlane_ne_zero hcut
  field_simp [left_ne_zero_of_mul hn, right_ne_zero_of_mul hn]

section Square

variable {K : Type*} [NontriviallyNormedField K] [CharZero K]

theorem palindromic_w_ne_zero {a b k x R : K} (ha : a ≠ 0) (hR : R ≠ 0)
    (hP : R ^ 2 = palindromicP a b k x) (hΔ : palindromicDelta a b k = 0) : palindromicW a b x ≠ 0 := by
  have h := palindromic_w_sq a b k x
  rw [hΔ, zero_mul, add_zero, ← hP] at h
  exact fun hz => (mul_ne_zero (mul_ne_zero (by norm_num : (4 : K) ≠ 0) ha) (pow_ne_zero 2 hR))
    (by rw [← h, hz, zero_pow (by decide)])

omit [CharZero K] in
theorem hasDerivAt_palindromic_q_over_w {a b x : K} (hW : palindromicW a b x ≠ 0) :
    HasDerivAt (fun y => palindromicQ a b y / palindromicW a b y)
      (a * b * (1 - x ^ 2) / palindromicW a b x ^ 2) x := by
  have D := ((hasDerivAt_id' x).pow 2).const_add 1
  have E := (hasDerivAt_id' x).const_mul b
  refine (((D.const_mul a).add E).div ((D.const_mul (2 * a)).add E) hW).congr_deriv ?_
  simp only [mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  simp only [palindromicW, Pi.add_apply, Pi.pow_apply]
  congr 1
  ring

theorem hasDerivAt_palindromic_w_over_root {a b k x : K} {root : K → K} (hR : root x ≠ 0)
    (hP : root x ^ 2 = palindromicP a b k x) (hΔ : palindromicDelta a b k = 0)
    (droot : HasDerivAt root (palindromicP' a b k x / (2 * root x)) x) :
    HasDerivAt (fun y => palindromicW a b y / root y) 0 x := by
  have dW := ((((hasDerivAt_id' x).pow 2).const_add 1).const_mul (2 * a)).add ((hasDerivAt_id' x).const_mul b)
  refine (dW.div droot hR).congr_deriv ?_
  simp only [mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one, div_eq_zero_iff, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)]
  refine Or.inl ?_
  change (2 * a * (2 * x) + b) * root x - palindromicW a b x * (palindromicP' a b k x / (2 * root x)) = 0
  field_simp
  unfold palindromicW palindromicP palindromicP' palindromicQ at *
  unfold palindromicDelta at hΔ
  linear_combination (x - x ^ 3) * hΔ + 2 * (b + 4 * a * x) * hP

end Square

theorem hasDerivAt_palindromic_square_log_real {a b k x : ℝ} {root : ℝ → ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hR : root x ≠ 0) (hP : root x ^ 2 = palindromicP a b k x) (hΔ : palindromicDelta a b k = 0)
    (hQ : palindromicQ a b x ≠ 0)
    (droot : HasDerivAt root (palindromicP' a b k x / (2 * root x)) x) :
    HasDerivAt (fun y => palindromicW a b y / root y * Real.log (palindromicQ a b y / palindromicW a b y) / b)
      (a * (1 - x ^ 2) / (palindromicQ a b x * root x)) x := by
  have hW := palindromic_w_ne_zero ha hR hP hΔ
  have d := (hasDerivAt_palindromic_q_over_w hW).log (div_ne_zero hQ hW)
  refine (((hasDerivAt_palindromic_w_over_root hR hP hΔ droot).mul d).div_const b).congr_deriv ?_
  simp only [zero_mul, zero_add]
  field_simp

theorem hasDerivAt_palindromic_square_log_complex {a b k σ x : ℂ} {root : ℂ → ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hR : root x ≠ 0) (hP : root x ^ 2 = palindromicP a b k x) (hΔ : palindromicDelta a b k = 0)
    (hQ : palindromicQ a b x ≠ 0)
    (droot : HasDerivAt root (palindromicP' a b k x / (2 * root x)) x)
    (hcut : σ * (palindromicQ a b x / palindromicW a b x) ∈ Complex.slitPlane) :
    HasDerivAt (fun y => palindromicW a b y / root y * Complex.log (σ * (palindromicQ a b y / palindromicW a b y)) / b)
      (a * (1 - x ^ 2) / (palindromicQ a b x * root x)) x := by
  have hW := palindromic_w_ne_zero ha hR hP hΔ
  have hσ := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hcut)
  have d := ((hasDerivAt_palindromic_q_over_w hW).const_mul σ).clog hcut
  refine (((hasDerivAt_palindromic_w_over_root hR hP hΔ droot).mul d).div_const b).congr_deriv ?_
  simp only [zero_mul, zero_add]
  field_simp

end OSR.Toolkit
