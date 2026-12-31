module

public import OSR.FractionalPower.Functions
public import OSR.Toolkit.Hypergeometric2F1
public import OSR.Toolkit.HypergeometricPFQ
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp -- shake: keep (`field_simp`)
import Mathlib.Tactic.LinearCombination -- shake: keep (`linear_combination`)
import Mathlib.Tactic.Ring -- shake: keep (`ring`)
import OSR.Toolkit.IncompleteGammaSeries

@[expose] public section

/-! # Exponential moments for monomial ProductLog substitution -/

namespace OSR.RubiExtension.Lambert

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}
variable {F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜}

/-- An ordinary exponential moment, retaining the written branch of the power. -/
theorem ordinary_moment (K : PowerDerivativeLaws I P) (L : PFQLaws F I.exp)
    {s r t : 𝕜} (hs : ¬IsNonpositiveInteger s) (hp : P.powDefined t s) :
    HasDerivAt (fun v => P.pow v s / s * F {s} {s + 1} (r * v))
      (I.exp (r * t) * P.pow t (s - 1)) t := by
  have hsn : ∀ j : ℕ, s ≠ -j := fun j hj => hs ⟨j, hj⟩
  have ht := K.ne_zero _ _ hp
  obtain ⟨D, hD, h⟩ := L.step (a := 0) (b := 0) (by simp) hsn (r * t)
  simp only [Multiset.cons_zero, L.exp] at hD h
  have hF := hD.comp t ((hasDerivAt_id t).const_mul r)
  have H := ((K.hasDerivAt_pow_div hp).div_const s).fun_mul hF
  apply H.congr_deriv
  simp only [Function.comp_apply, mul_one]
  have hp' : P.pow t (s - 1) = P.pow t s * t⁻¹ := by
    rw [K.pow_eq_pow_mul_zpow (-1) ht (show s - 1 = s + ((-1 : ℤ) : 𝕜) by simp [sub_eq_add_neg]),
      zpow_neg_one]
  rw [hp']
  have hs₀ : s ≠ 0 := by simpa using hsn 0
  generalize F {s} {s + 1} (r * t) = f at h ⊢
  generalize I.exp (r * t) = e at h ⊢
  field_simp [hs₀]
  linear_combination P.pow t s * h

/-- The 1F1 factor in the derivative of the logarithmic 2F2 moment. -/
private theorem one_two [CharZero 𝕜] (L : PFQLaws F I.exp) (z : 𝕜) :
    z * F {1} {2} z = I.exp z - 1 := by
  have hn : ∀ j : ℕ, (1 : 𝕜) ≠ -j := by
    intro j hj
    have bad : ((j + 1 : ℕ) : 𝕜) = 0 := by push_cast; linear_combination hj
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j) bad
  obtain ⟨d, hd, hs⟩ := L.step (a := 0) (b := 0) (by simp) hn z
  obtain ⟨e, he, ht⟩ := L.one hn z
  simp only [Multiset.cons_zero, L.exp, one_mul, one_add_one_eq_two] at hd hs he ht
  rw [← hd.unique he] at ht
  linear_combination hs - ht

/-- The zero-order moment uses 2F2 and the logarithm of the coordinate,
not the logarithm of the scaled coordinate. The rate can also be zero. -/
theorem logarithmic_moment [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (L : PFQLaws F I.exp) {r t : 𝕜} (ht : t ≠ 0) (hlog : HasDerivAt I.ln t⁻¹ t) :
    HasDerivAt (fun v => I.ln v + (r * v) * F {1, 1} {2, 2} (r * v))
      (I.exp (r * t) / t) t := by
  have hn : ∀ j : ℕ, (1 : 𝕜) ≠ -j := by
    intro j hj
    have bad : ((j + 1 : ℕ) : 𝕜) = 0 := by push_cast; linear_combination hj
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j) bad
  have H := hasDerivAt_pow_mul_hypergeometric_equal_parameters K L
    (b := -r) (d := 1) (t := t) hn (K.defined_one (by simpa using ht))
  simp only [one_mul, neg_mul, neg_neg, K.pow_one, one_add_one_eq_two] at H
  have h := hlog.fun_add (H.const_mul r)
  have e := one_two L (r * t)
  convert h using 1
  · funext v
    ring
  · field_simp
    linear_combination -e

/-- No exponential divisor occurs when the rate is zero. -/
theorem zero_rate_moment (K : PowerDerivativeLaws I P) {s t : 𝕜}
    (hs : s ≠ 0) (hp : P.powDefined t s) :
    HasDerivAt (fun v => P.pow v s / s) (P.pow t (s - 1)) t := by
  apply ((K.deriv t s hp).div_const s).congr_deriv
  field_simp

/-- One finite recurrence step, from order `-k` to `-(k+1)`. -/
theorem negative_moment_step [CharZero 𝕜] (C : TrigAndExpLaws I) {J : 𝕜 → 𝕜}
    {r t : 𝕜} (k : ℕ) (ht : t ≠ 0)
    (hJ : HasDerivAt J (I.exp (r * t) / t ^ (k + 1)) t) :
    HasDerivAt (fun v => (r * J v - I.exp (r * v) / v ^ (k + 1)) / (↑k + 1))
      (I.exp (r * t) / t ^ (k + 2)) t := by
  have hk : (↑k + 1 : 𝕜) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have hE := (C.exp (r * t)).comp t ((hasDerivAt_id t).const_mul r)
  have hP := (hasDerivAt_id t).pow (k + 1)
  have h := ((hJ.const_mul r).fun_sub (hE.fun_div hP (pow_ne_zero _ ht))).div_const (↑k + 1)
  apply h.congr_deriv
  simp only [Function.comp_apply, Pi.pow_apply, id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    pow_succ _ (k + 1), pow_succ _ k]
  field_simp
  ring

/-- `negativeMoment E J₀ r k` is the finite recurrence for order `-k`. -/
noncomputable def negativeMoment [CharZero 𝕜] (E J₀ : 𝕜 → 𝕜) (r : 𝕜) : ℕ → 𝕜 → 𝕜
  | 0 => J₀
  | k + 1 => fun v => (r * negativeMoment E J₀ r k v - E (r * v) / v ^ (k + 1)) / (↑k + 1)

/-- Induction closes every nonpositive integer order from the logarithmic base. -/
theorem negative_moment_all_orders [CharZero 𝕜] (C : TrigAndExpLaws I) {J₀ : 𝕜 → 𝕜}
    {r t : 𝕜} (k : ℕ) (ht : t ≠ 0) (h₀ : HasDerivAt J₀ (I.exp (r * t) / t) t) :
    HasDerivAt (negativeMoment I.exp J₀ r k) (I.exp (r * t) / t ^ (k + 1)) t := by
  induction k with
  | zero => simpa [negativeMoment] using h₀
  | succ k ih => exact negative_moment_step C k ht ih

/-- The written ordinary moment over `ℝ`. -/
theorem ordinary_moment_holds_real {s r t : ℝ} (hs : ¬IsNonpositiveInteger s)
    (hp : PowerExtension.real.powDefined t s) :
    HasDerivAt (fun v => v ^ s / s * realHypergeometricPFQ {s} {s + 1} (r * v))
      (Real.exp (r * t) * t ^ (s - 1)) t :=
  ordinary_moment PowerDerivativeLaws.real realHypergeometricPFQ_interpretationLaws hs hp

/-- The written logarithmic moment over `ℝ`. -/
theorem logarithmic_moment_holds_real {r t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun v => Real.log v + (r * v) * realHypergeometricPFQ {1, 1} {2, 2} (r * v))
      (Real.exp (r * t) / t) t :=
  logarithmic_moment PowerDerivativeLaws.real realHypergeometricPFQ_interpretationLaws (ne_of_gt ht) (Real.hasDerivAt_log (ne_of_gt ht))

/-- The written negative-order step over `ℝ`. -/
theorem negative_moment_step_holds_real {J : ℝ → ℝ} {r t : ℝ}
    (k : ℕ) (ht : t ≠ 0) (hJ : HasDerivAt J (Real.exp (r * t) / t ^ (k + 1)) t) :
    HasDerivAt (fun v => (r * J v - Real.exp (r * v) / v ^ (k + 1)) / (↑k + 1))
      (Real.exp (r * t) / t ^ (k + 2)) t :=
  negative_moment_step TrigAndExpLaws.real k ht hJ

/-- The zero-rate power moment over `ℝ`. -/
theorem zero_rate_moment_holds_real {s t : ℝ}
    (hs : s ≠ 0) (hp : PowerExtension.real.powDefined t s) :
    HasDerivAt (fun v => v ^ s / s) (t ^ (s - 1)) t :=
  zero_rate_moment PowerDerivativeLaws.real hs hp

/-- The written ordinary moment over `ℂ`. -/
theorem ordinary_moment_holds_complex {s r t : ℂ} (hs : ¬IsNonpositiveInteger s)
    (hp : PowerExtension.complex.powDefined t s) :
    HasDerivAt (fun v => v ^ s / s * hypergeometricPFQ {s} {s + 1} (r * v))
      (Complex.exp (r * t) * t ^ (s - 1)) t :=
  ordinary_moment PowerDerivativeLaws.complex pfqLaws_hypergeometricPFQ hs hp

/-- The written logarithmic moment over `ℂ`. -/
theorem logarithmic_moment_holds_complex {r t : ℂ} (ht : t ∈ Complex.slitPlane) :
    HasDerivAt (fun v => Complex.log v + (r * v) * hypergeometricPFQ {1, 1} {2, 2} (r * v))
      (Complex.exp (r * t) / t) t :=
  logarithmic_moment PowerDerivativeLaws.complex pfqLaws_hypergeometricPFQ (Complex.slitPlane_ne_zero ht) (Complex.hasDerivAt_log ht)

/-- The written negative-order step over `ℂ`. -/
theorem negative_moment_step_holds_complex {J : ℂ → ℂ} {r t : ℂ}
    (k : ℕ) (ht : t ≠ 0) (hJ : HasDerivAt J (Complex.exp (r * t) / t ^ (k + 1)) t) :
    HasDerivAt (fun v => (r * J v - Complex.exp (r * v) / v ^ (k + 1)) / (↑k + 1))
      (Complex.exp (r * t) / t ^ (k + 2)) t :=
  negative_moment_step TrigAndExpLaws.complex k ht hJ

/-- The zero-rate power moment over `ℂ`. -/
theorem zero_rate_moment_holds_complex {s t : ℂ}
    (hs : s ≠ 0) (hp : PowerExtension.complex.powDefined t s) :
    HasDerivAt (fun v => v ^ s / s) (t ^ (s - 1)) t :=
  zero_rate_moment PowerDerivativeLaws.complex hs hp

end OSR.RubiExtension.Lambert
