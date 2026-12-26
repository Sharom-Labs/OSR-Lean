module

public import OSR.Toolkit.QuarticRational
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

/-! # Rational quartic numerators from a cubic and a quadratic

Write the normalized sextic as `(U² + β V²)/4`, with `U=2x³+p x`
and `V=m−2x²`. The normalized numerator is `(V' U − U' V)/4`.
Over ℂ this gives the logarithm of `(U+i√β V)/(U−i√β V)`.
Over ℝ multiply by `q−x²−i√β x`, where `q=−(p+m)/2`; the imaginary
part of the product is constant. Splitting its argument then gives real
arctangents with no poles. -/

namespace OSR.Toolkit

/-- The real and imaginary parts used in both primitive formulas. -/
def quarticCubicU {K : Type*} [Ring K] (p x : K) : K := 2 * x ^ 3 + p * x

def quarticCubicV {K : Type*} [Ring K] (m x : K) : K := m - 2 * x ^ 2

def quarticCubicD {K : Type*} [Field K] (p m β x : K) : K :=
  (quarticCubicU p x ^ 2 + β * quarticCubicV m x ^ 2) / 4

def quarticCubicNum {K : Type*} [Field K] (p m x : K) : K :=
  x ^ 4 - (p + 3 * m) / 2 * x ^ 2 - m * p / 4

/-- Trinomial coefficient equations of §1.3.4 #15 in monic units. -/
theorem quartic_rational_trinomial_coefficients {K : Type*} [Field K] [CharZero K] {A B u v w : K}
    (hu : u ≠ 0) (hH : 3 * u - A * v ≠ 0)
    (h₁ : (3 * u - A * v) ^ 2 = (2 * A ^ 2 - B * u) * (6 * A - B * v))
    (h₂ : u * (3 * u - A * v) * w + 2 * (6 * A - B * v) * u ^ 2 -
      A ^ 2 * v * (3 * u - A * v) - 2 * A ^ 3 * (6 * A - B * v) = 0) :
    let H := 3 * u - A * v
    let J := 6 * A - B * v
    let m := 2 * H / J
    let β := v + 2 * A * J / H
    let p := v - β
    J ≠ 0 ∧ m ≠ 0 ∧ β * m ^ 2 / 4 = u ∧ p ^ 2 / 4 - β * m = w ∧
      -(p + 3 * m) / 2 = B ∧ -m * p / 4 = A := by
  let H := 3 * u - A * v
  let J := 6 * A - B * v
  let m := 2 * H / J
  let β := v + 2 * A * J / H
  let p := v - β
  have hJ : J ≠ 0 := fun h => (pow_ne_zero 2 hH) (by simpa [show 6 * A - B * v = 0 from h] using h₁)
  have hm : m ≠ 0 := div_ne_zero (mul_ne_zero (two_ne_zero' K) hH) hJ
  have hs : m * J = 2 * H := by dsimp only [m]; field_simp
  have hH' : H ≠ 0 := hH
  have hp : -m * p / 4 = A := by
    dsimp only [m, p, β]
    field_simp; ring
  have ht : m ^ 2 * J ^ 2 = 4 * H ^ 2 := by
    calc
      _ = (m * J) ^ 2 := by ring
      _ = _ := by rw [hs]; ring
  have hA : 3 * m ^ 2 + 2 * B * m - 4 * A = 0 := by
    apply (mul_right_cancel₀ (pow_ne_zero 2 hJ))
    have hh : H ^ 2 = (2 * A ^ 2 - B * u) * J := h₁
    have hj : J = 6 * A - B * v := rfl
    have hh' : H = 3 * u - A * v := rfl
    clear_value m H J
    linear_combination 3 * ht + 2 * B * J * hs + 12 * hh + 4 * A * J * (-hj) + 4 * B * J * hh'
  have hB : -(p + 3 * m) / 2 = B := by
    apply (mul_right_cancel₀ hm)
    clear_value p m
    linear_combination 2 * hp - hA / 2
  have hu' : β * m ^ 2 / 4 = u := by
    change m * (6 * A - B * v) = 2 * (3 * u - A * v) at hs
    have hv : β = v - p := by dsimp only [p]; ring
    rw [hv]
    clear_value p m
    linear_combination hs / 6 + v * hA / 12 + m * hp
  refine ⟨hJ, hm, hu', ?_, hB, hp⟩
  change p ^ 2 / 4 - β * m = w
  have h' : u * H * w + 2 * J * u ^ 2 - A ^ 2 * v * H - 2 * A ^ 3 * J = 0 := h₂
  have hv : v = p + β := by dsimp only [p]; ring
  apply (mul_left_cancel₀ (mul_ne_zero hu hH'))
  apply (mul_right_cancel₀ hm)
  clear_value p β m H J
  rw [← hu', ← hp, hv] at h'
  rw [← hu']
  linear_combination -m * h' + 2 * ((β * m ^ 2 / 4) ^ 2 - (-m * p / 4) ^ 3) * hs

def quarticCubicRatio (p m T x : ℂ) : ℂ :=
  (quarticCubicU p x + T * quarticCubicV m x) / (quarticCubicU p x - T * quarticCubicV m x)

theorem quartic_cubic_factor {K : Type*} [Field K] [CharZero K] {p m β T x : K} (h : T ^ 2 = -β) :
    (quarticCubicU p x + T * quarticCubicV m x) * (quarticCubicU p x - T * quarticCubicV m x) =
      4 * quarticCubicD p m β x := by
  unfold quarticCubicD
  linear_combination -quarticCubicV m x ^ 2 * h

private theorem hasDerivAt_quarticCubicU {K : Type*} [NontriviallyNormedField K] (p x : K) :
    HasDerivAt (quarticCubicU p) (6 * x ^ 2 + p) x := by
  have dx := hasDerivAt_id' x
  refine (((dx.fun_pow 3).const_mul 2).fun_add (dx.const_mul p)).congr_deriv ?_
  ring

private theorem hasDerivAt_quarticCubicV {K : Type*} [NontriviallyNormedField K] (m x : K) :
    HasDerivAt (quarticCubicV m) (-(4 * x)) x := by
  refine (((hasDerivAt_id' x).fun_pow 2).const_mul 2 |>.const_sub m).congr_deriv ?_
  ring

theorem hasDerivAt_quarticCubicRatio {p m β T x : ℂ} (hT : T ^ 2 = -β) (hD : quarticCubicD p m β x ≠ 0) :
    HasDerivAt (quarticCubicRatio p m T) (2 * T * quarticCubicNum p m x / quarticCubicD p m β x * quarticCubicRatio p m T x) x := by
  have hf := quartic_cubic_factor (p := p) (m := m) (x := x) hT
  have hf' := mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hD
  rw [← hf] at hf'
  have du := hasDerivAt_quarticCubicU p x
  have dv := (hasDerivAt_quarticCubicV m x).const_mul T
  refine ((du.fun_add dv).fun_div (du.fun_sub dv) (right_ne_zero_of_mul hf')).congr_deriv ?_
  rw [show quarticCubicD p m β x = (quarticCubicU p x + T * quarticCubicV m x) *
    (quarticCubicU p x - T * quarticCubicV m x) / 4 by rw [hf]; ring]
  unfold quarticCubicRatio
  field_simp [left_ne_zero_of_mul hf', right_ne_zero_of_mul hf']
  unfold quarticCubicNum quarticCubicU quarticCubicV
  ring

theorem hasDerivAt_quartic_rational_log {p m β T σ x : ℂ} (hT : T ^ 2 = -β) (hT0 : T ≠ 0)
    (hD : quarticCubicD p m β x ≠ 0) (hC : σ * quarticCubicRatio p m T x ∈ Complex.slitPlane) :
    HasDerivAt (fun w => Complex.log (σ * quarticCubicRatio p m T w) / (2 * T))
      (quarticCubicNum p m x / quarticCubicD p m β x) x := by
  have d := (((hasDerivAt_quarticCubicRatio hT hD).const_mul σ).clog hC).div_const (2 * T)
  refine d.congr_deriv ?_
  have h := Complex.slitPlane_ne_zero hC
  field_simp [left_ne_zero_of_mul h, right_ne_zero_of_mul h]

def quarticCubicN {K : Type*} [Field K] (p m β q x : K) : K :=
  quarticCubicU p x * (q - x ^ 2) + β * (x * quarticCubicV m x)

private theorem hasDerivAt_quarticCubicN (p m β q x : ℝ) :
    HasDerivAt (quarticCubicN p m β q)
      ((6 * x ^ 2 + p) * (q - x ^ 2) - 2 * x * quarticCubicU p x + β * (m - 6 * x ^ 2)) x := by
  have dx := hasDerivAt_id' x
  have dq := (dx.fun_pow 2).const_sub q
  have d := ((hasDerivAt_quarticCubicU p x).fun_mul dq).fun_add
    ((dx.fun_mul (hasDerivAt_quarticCubicV m x)).const_mul β)
  refine d.congr_deriv ?_
  unfold quarticCubicV
  ring

theorem hasDerivAt_quartic_rational_atan {p m β t : ℝ} (hm : m ≠ 0) (hβ : 0 < β)
    (hq : -(p + m) / 2 ≠ 0) :
    let q := -(p + m) / 2
    let B := Real.sqrt β
    HasDerivAt (fun x => (quarticRationalPair q (β - 3 * q) B x -
      Real.arctan (quarticCubicN p m β q x / (B * q * m))) / B)
      (quarticCubicNum p m t / quarticCubicD p m β t) t := by
  let q := -(p + m) / 2
  let B := Real.sqrt β
  let v := β - 3 * q
  let D := quarticCubicD p m β t
  let P := quarticRationalP q v t
  let N := quarticCubicN p m β q t
  let N' := (6 * t ^ 2 + p) * (q - t ^ 2) - 2 * t * quarticCubicU p t + β * (m - 6 * t ^ 2)
  let C := B * q * m
  have hB : B ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  have hBs : B ^ 2 = β := Real.sq_sqrt hβ.le
  have hBv : B ^ 2 = v + 3 * q := by rw [hBs]; dsimp [v]; ring
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero hB hq) hm
  have hfac : C ^ 2 + N ^ 2 = 4 * D * P := by
    change (B * q * m) ^ 2 + _ = _
    rw [mul_pow, mul_pow, hBs]
    unfold N D P v q quarticCubicN quarticCubicD quarticRationalP quarticCubicU quarticCubicV
    ring
  have hcan : (t ^ 2 + q) * D - q * m * N' / 4 = quarticCubicNum p m t * P := by
    unfold D P N' q v quarticCubicNum quarticCubicD quarticRationalP quarticCubicU quarticCubicV
    ring
  have hDP : 4 * D * P ≠ 0 := by rw [← hfac]; exact (by positivity : 0 < C ^ 2 + N ^ 2).ne'
  have hD : D ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hDP)
  have hP : P ≠ 0 := right_ne_zero_of_mul hDP
  have dp : HasDerivAt (fun x => quarticRationalPair q v B x) (B * (t ^ 2 + q) / P) t := by
    by_cases h : 0 ≤ q - v
    · simpa only [quarticRationalPair, ite_eq_left h] using
        hasDerivAt_quartic_rational_real_shift (t := t) hB (Real.sq_sqrt h) hBv
    · have h' : 0 ≤ v - q := by linarith [lt_of_not_ge h]
      simpa only [quarticRationalPair, ite_eq_right h] using
        hasDerivAt_quartic_rational_imaginary_shift (t := t) hq (Real.sq_sqrt h') hBv
  have dn : HasDerivAt (fun x => Real.arctan (quarticCubicN p m β q x / C)) (C * N' / (4 * D * P)) t := by
    refine ((Real.hasDerivAt_arctan' _).comp t ((hasDerivAt_quarticCubicN p m β q t).div_const C)).congr_deriv ?_
    change (1 + (N / C) ^ 2)⁻¹ * (N' / C) = _
    rw [← hfac]
    field_simp
  refine ((dp.fun_sub dn).div_const B).congr_deriv ?_
  change (B * (t ^ 2 + q) / P - C * N' / (4 * D * P)) / B = quarticCubicNum p m t / D
  field_simp
  dsimp only [C]
  linear_combination 4 * B * hcan

end OSR.Toolkit
