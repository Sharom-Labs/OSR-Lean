module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

/-! # Real primitive of a normalized quartic-over-sextic rational function

The first pair of arctangents uses one of two formulas, selected by the
sign of the shift radicand `s - v`. The selection is constant in `x`.
The third arctangent cancels the extra quartic derivative denominator.
-/

namespace OSR.Toolkit

/-- The denominator normalized by its leading coefficient. -/
def quarticRationalD {𝕜 : Type*} [Field 𝕜] (s v x : 𝕜) : 𝕜 :=
  x ^ 6 + v * x ^ 4 - s * (v + 3 * s / 4) * x ^ 2 + s ^ 2 * (v + 3 * s) / 4

/-- The common denominator of the first two arctangent derivatives, divided by 16. -/
def quarticRationalP {𝕜 : Type*} [Field 𝕜] (s v x : 𝕜) : 𝕜 :=
  x ^ 4 + (v + s) * x ^ 2 + s ^ 2

/-- The numerator of the third arctangent's argument after normalization. -/
def quarticRationalN {𝕜 : Type*} [Field 𝕜] (s v x : 𝕜) : 𝕜 :=
  x * (s * v - (2 * v + s) * x ^ 2 - 2 * x ^ 4)

/-- The third arctangent's derivative denominator factors into the normalized
integrand denominator and that of the first two arctangent derivatives. -/
theorem quartic_rational_denominator_factor {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (s v x : 𝕜) :
    s ^ 4 * (v + 3 * s) + quarticRationalN s v x ^ 2 =
      4 * quarticRationalD s v x * quarticRationalP s v x := by
  unfold quarticRationalD quarticRationalN quarticRationalP
  ring

/-- The cancellation of the extra quartic polynomial denominator. -/
theorem quartic_rational_numerator_cancel {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (s v x : 𝕜) :
    (x ^ 2 + s) * quarticRationalD s v x -
      s ^ 2 * (s * v - 3 * (2 * v + s) * x ^ 2 - 10 * x ^ 4) / 4 =
        (x ^ 4 + 3 * s ^ 2 / 4) * quarticRationalP s v x := by
  unfold quarticRationalD quarticRationalP
  ring

/-- Derivative of the normalized third arctangent, for either sign of the
other arctangents' radicand. -/
theorem hasDerivAt_quartic_rational_third {s v B t : ℝ} (hs : s ≠ 0) (hB : B ≠ 0)
    (hβ : B ^ 2 = v + 3 * s) :
    HasDerivAt (fun x => Real.arctan (quarticRationalN s v x / (s ^ 2 * B)))
      (s ^ 2 * B * (s * v - 3 * (2 * v + s) * t ^ 2 - 10 * t ^ 4) /
        (4 * quarticRationalD s v t * quarticRationalP s v t)) t := by
  have h1 := hasDerivAt_id' t
  have dN : HasDerivAt (quarticRationalN s v)
      (s * v - 3 * (2 * v + s) * t ^ 2 - 10 * t ^ 4) t := by
    refine (h1.fun_mul ((((h1.pow 2).const_mul (2 * v + s)).const_sub (s * v)).fun_sub
      ((h1.pow 4).const_mul 2))).congr_deriv ?_
    simp only [Pi.pow_apply]
    ring
  let S := s ^ 2 * B
  have hS : S ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hB
  have d := dN.div_const S
  refine (Real.hasDerivAt_arctan' _ |>.comp t d).congr_deriv ?_
  have fac : S ^ 2 * (1 + (quarticRationalN s v t / S) ^ 2) =
      4 * quarticRationalD s v t * quarticRationalP s v t := by
    rw [← quartic_rational_denominator_factor]
    calc
      _ = S ^ 2 + quarticRationalN s v t ^ 2 := by field_simp
      _ = _ := by dsimp only [S]; rw [mul_pow, ← hβ]; ring
  rw [← fac]
  field_simp [hS, show 0 < 1 + (quarticRationalN s v t / S) ^ 2 by positivity]
  dsimp only [S]
  ring

/-- Pair derivative on the real-shift chart. -/
theorem hasDerivAt_quartic_rational_real_shift {s v A B t : ℝ} (hB : B ≠ 0)
    (hα : A ^ 2 = s - v) (hβ : B ^ 2 = v + 3 * s) :
    HasDerivAt (fun x => Real.arctan ((A + 2 * x) / B) - Real.arctan ((A - 2 * x) / B))
      (B * (t ^ 2 + s) / quarticRationalP s v t) t := by
  let U := fun x : ℝ => (A + 2 * x) / B
  let V := fun x : ℝ => (A - 2 * x) / B
  have da : HasDerivAt U (2 / B) t := by
    simpa using (((hasDerivAt_id' t).const_mul 2).const_add A).div_const B
  have db : HasDerivAt V (-2 / B) t := by
    simpa using (((hasDerivAt_id' t).const_mul 2).const_sub A).div_const B
  refine (((Real.hasDerivAt_arctan' (U t)).comp t da).fun_sub
    ((Real.hasDerivAt_arctan' (V t)).comp t db)).congr_deriv ?_
  have eqP : B ^ 4 * ((1 + U t ^ 2) * (1 + V t ^ 2)) = 16 * quarticRationalP s v t := by
    dsimp only [U, V]
    calc
      _ = (B ^ 2 + (A + 2 * t) ^ 2) * (B ^ 2 + (A - 2 * t) ^ 2) := by field_simp
      _ = (B ^ 2 + A ^ 2 + 4 * t ^ 2) ^ 2 - 16 * A ^ 2 * t ^ 2 := by ring
      _ = _ := by rw [hα, hβ]; unfold quarticRationalP; ring
  have e' : quarticRationalP s v t = B ^ 4 * ((1 + U t ^ 2) * (1 + V t ^ 2)) / 16 :=
    (eq_div_iff (by norm_num)).2 (by linear_combination -eqP)
  rw [e']
  have hu : 0 < 1 + U t ^ 2 := by positivity
  have hv : 0 < 1 + V t ^ 2 := by positivity
  field_simp [hB, hu.ne', hv.ne']
  dsimp only [U, V]
  field_simp
  have hAB : A ^ 2 + B ^ 2 = 4 * s := by linear_combination hα + hβ
  linear_combination 4 * hAB

/-- When the shift radicand is negative, two real arctangents with different
scales have exactly the derivative of the pair in the printed formula. -/
theorem hasDerivAt_quartic_rational_imaginary_shift {s v A B t : ℝ} (hs : s ≠ 0)
    (hα : A ^ 2 = v - s) (hβ : B ^ 2 = v + 3 * s) :
    HasDerivAt (fun x => Real.arctan (2 * x / (B + A)) + Real.arctan (2 * x / (B - A)))
      (B * (t ^ 2 + s) / quarticRationalP s v t) t := by
  have hBA : (B + A) * (B - A) = 4 * s := by linear_combination hβ - hα
  have hab : (B + A) * (B - A) ≠ 0 := by rw [hBA]; exact mul_ne_zero (by norm_num) hs
  have h₁ := left_ne_zero_of_mul hab
  have h₂ := right_ne_zero_of_mul hab
  let U := fun x : ℝ => 2 * x / (B + A)
  let V := fun x : ℝ => 2 * x / (B - A)
  have da : HasDerivAt U (2 / (B + A)) t := by simpa using ((hasDerivAt_id' t).const_mul 2).div_const _
  have db : HasDerivAt V (2 / (B - A)) t := by simpa using ((hasDerivAt_id' t).const_mul 2).div_const _
  refine (((Real.hasDerivAt_arctan' (U t)).comp t da).fun_add
    ((Real.hasDerivAt_arctan' (V t)).comp t db)).congr_deriv ?_
  have eqP : ((B + A) ^ 2 + 4 * t ^ 2) * ((B - A) ^ 2 + 4 * t ^ 2) =
      16 * quarticRationalP s v t := by
    calc
      _ = ((B + A) * (B - A)) ^ 2 + 8 * (B ^ 2 + A ^ 2) * t ^ 2 + 16 * t ^ 4 := by ring
      _ = _ := by rw [hBA, hα, hβ]; unfold quarticRationalP; ring
  rw [show quarticRationalP s v t =
      ((B + A) ^ 2 + 4 * t ^ 2) * ((B - A) ^ 2 + 4 * t ^ 2) / 16 from
    (eq_div_iff (by norm_num)).2 (by linear_combination -eqP)]
  dsimp only [U, V]
  have term (C : ℝ) (hC : C ≠ 0) :
      (1 + (2 * t / C) ^ 2)⁻¹ * (2 / C) = 2 * C / (C ^ 2 + 4 * t ^ 2) := by
    have hp : 0 < C ^ 2 + 4 * t ^ 2 := by positivity
    have hq : 0 < 1 + (2 * t / C) ^ 2 := by positivity
    field_simp [hC, hp.ne', hq.ne']
    ring
  simp only [one_div, term _ h₁, term _ h₂]
  have hp : 0 < (B + A) ^ 2 + 4 * t ^ 2 := by positivity
  have hq : 0 < (B - A) ^ 2 + 4 * t ^ 2 := by positivity
  field_simp [hp.ne', hq.ne']
  linear_combination 4 * B * hBA

/-- The first two arctangents can always be taken real, with the scales chosen
using the sign of the shift radicand (independent of the evaluation point). -/
def quarticRationalPair (s v B x : ℝ) : ℝ :=
  if 0 ≤ s - v then
    Real.arctan ((Real.sqrt (s - v) + 2 * x) / B) -
      Real.arctan ((Real.sqrt (s - v) - 2 * x) / B)
  else
    Real.arctan (2 * x / (B + Real.sqrt (v - s))) +
      Real.arctan (2 * x / (B - Real.sqrt (v - s)))

/-- The published sextic relation forces the normalized denominator to have
no real zeros when `s ≠ 0` and `v + 3s > 0`. -/
theorem quarticRationalD_ne_zero {s v t : ℝ} (hs : s ≠ 0) (hβ : 0 < v + 3 * s) :
    quarticRationalD s v t ≠ 0 := by
  intro hD
  have h := quartic_rational_denominator_factor s v t
  rw [hD, mul_zero, zero_mul] at h
  exact (ne_of_gt (show 0 < s ^ 4 * (v + 3 * s) + quarticRationalN s v t ^ 2 by positivity)) h

/-- The normalized real primitive works on either shift chart. -/
theorem hasDerivAt_quartic_rational {s v t : ℝ} (hs : s ≠ 0) (hβ : 0 < v + 3 * s) :
    let B := Real.sqrt (v + 3 * s)
    HasDerivAt (fun x => (quarticRationalPair s v B x -
      Real.arctan (quarticRationalN s v x / (s ^ 2 * B))) / B)
      ((t ^ 4 + 3 * s ^ 2 / 4) / quarticRationalD s v t) t := by
  dsimp only
  let B := Real.sqrt (v + 3 * s)
  have hB : B ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  have hB2 : B ^ 2 = v + 3 * s := Real.sq_sqrt hβ.le
  have hp : HasDerivAt (fun x => quarticRationalPair s v B x)
      (B * (t ^ 2 + s) / quarticRationalP s v t) t := by
    by_cases h : 0 ≤ s - v
    · simpa only [quarticRationalPair, ite_eq_left h] using
        hasDerivAt_quartic_rational_real_shift (t := t) hB (Real.sq_sqrt h) hB2
    · have h' : 0 ≤ v - s := by linarith [lt_of_not_ge h]
      simpa only [quarticRationalPair, ite_eq_right h] using
        hasDerivAt_quartic_rational_imaginary_shift (t := t) hs (Real.sq_sqrt h') hB2
  have hD := quarticRationalD_ne_zero (t := t) hs hβ
  have hP : quarticRationalP s v t ≠ 0 := by
    intro hh
    have h := quartic_rational_denominator_factor s v t
    rw [hh, mul_zero] at h
    exact (ne_of_gt (show 0 < s ^ 4 * (v + 3 * s) + quarticRationalN s v t ^ 2 by positivity)) h
  refine ((hp.fun_sub (hasDerivAt_quartic_rational_third (t := t) hs hB hB2)).div_const
    B).congr_deriv ?_
  field_simp [hB, hD, hP]
  linear_combination 4 * quartic_rational_numerator_cancel s v t

end OSR.Toolkit
