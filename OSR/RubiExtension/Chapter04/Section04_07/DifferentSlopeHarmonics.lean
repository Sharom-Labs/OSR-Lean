module

public import Mathlib.Analysis.Complex.Basic
public import OSR.RubiExtension.Chapter04.Section04_07.TwoAngleNormalization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul -- shake: keep (derivative method notation)
import Mathlib.Data.Nat.Choose.Sum -- shake: keep (`add_pow`)
import Mathlib.Tactic.FieldSimp -- shake: keep (`field_simp`)
import Mathlib.Tactic.LinearCombination -- shake: keep (`linear_combination`)
import Mathlib.Tactic.Ring -- shake: keep (`ring`)

@[expose] public section

/-! # Finite harmonic expansion at different slopes -/

namespace OSR.RubiExtension

open Finset
open Complex (I)

/-- The sine case uses the difference of the two exponential modes. -/
def harmonicSign (sine : Bool) : ℂ := if sine then -1 else 1

/-- The sine case divides the difference by `2 I` instead of `2`. -/
def harmonicUnit (sine : Bool) : ℂ := if sine then I else 1

noncomputable def harmonicNumerator (sine : Bool) (z : ℂ) : ℂ :=
  if sine then Complex.sin z else Complex.cos z

/-- The integer frequency is computed in the field, not by truncated subtraction. -/
def harmonicRate (m j : ℕ) : ℂ := I * ((m : ℂ) - 2 * j)

/-- All residuals keep the original angular head and its source domain. -/
def DifferentSlopeHarmonics : Prop :=
  ∀ (sine : Bool) (g : AngleHead) (u a b c d x : ℂ) (m n : ℕ) (J : ℕ → ℂ → ℂ),
    (g = .sec ∨ g = .csc ∨ g = .tan ∨ g = .cot) → 0 < m → 0 < n →
    b ≠ 0 → d ≠ 0 → d ≠ b → d ≠ -b → circularComplex.HeadRegular g (c+d*x) →
    (∀ j ∈ range (m+1), HasDerivAt (J j)
      (Complex.exp (harmonicRate m j*b*x) * circularComplex.head g (c+d*x)^n) x) →
    HasDerivAt (fun t => u/(2*harmonicUnit sine)^m *
      ∑ j ∈ range (m+1), (m.choose j : ℂ) * harmonicSign sine^j *
        Complex.exp (harmonicRate m j*a) * J j t)
      (u * harmonicNumerator sine (a+b*x)^m * circularComplex.head g (c+d*x)^n) x

private theorem harmonic_numerator_eq (sine : Bool) (z : ℂ) :
    harmonicNumerator sine z =
      (Complex.exp (I*z) + harmonicSign sine * Complex.exp (-I*z)) / (2*harmonicUnit sine) := by
  rw [show I*z = z*I by ring, show -I*z = -z*I by ring]
  cases sine
  · simp [harmonicNumerator, harmonicSign, harmonicUnit, Complex.cos]
  · simp only [harmonicNumerator, harmonicSign, harmonicUnit, Bool.true_eq, ite_true, Complex.sin]
    field_simp [Complex.I_ne_zero]
    simp [Complex.I_sq]
    ring

private theorem harmonic_numerator_pow (sine : Bool) (a b x : ℂ) (m : ℕ) :
    harmonicNumerator sine (a+b*x)^m = ((2*harmonicUnit sine)^m)⁻¹ *
      ∑ j ∈ range (m+1), (m.choose j : ℂ) * harmonicSign sine^j *
        Complex.exp (harmonicRate m j*a) * Complex.exp (harmonicRate m j*b*x) := by
  rw [harmonic_numerator_eq, div_pow, div_eq_mul_inv, mul_comm _ ((2*harmonicUnit sine)^m)⁻¹,
    add_comm (Complex.exp (I*(a+b*x))) _, add_pow]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
  rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h : (j : ℂ) * (-I*(a+b*x)) + ((m-j : ℕ) : ℂ) * (I*(a+b*x)) =
      harmonicRate m j*a + harmonicRate m j*b*x := by
    rw [Nat.cast_sub hj']
    unfold harmonicRate
    ring
  have he := congrArg Complex.exp h
  simp only [Complex.exp_add] at he
  linear_combination ((m.choose j : ℂ) * harmonicSign sine^j) * he

/-- The literal expansion holds without invoking a terminal integration rule. -/
theorem different_slope_harmonics_holds_complex : DifferentSlopeHarmonics := by
  intro sine g u a b c d x m n J _ _ _ _ _ _ _ _ hJ
  have h := HasDerivAt.fun_sum (u := range (m+1)) fun j hj =>
    (hJ j hj).const_mul ((m.choose j : ℂ) * harmonicSign sine^j * Complex.exp (harmonicRate m j*a))
  apply (h.const_mul (u/(2*harmonicUnit sine)^m)).congr_deriv
  rw [harmonic_numerator_pow, mul_assoc u, mul_assoc (((2*harmonicUnit sine)^m)⁻¹), sum_mul,
    ← mul_assoc u, ← div_eq_mul_inv]
  congr 1
  exact sum_congr rfl fun j _ => by ring

end OSR.RubiExtension
