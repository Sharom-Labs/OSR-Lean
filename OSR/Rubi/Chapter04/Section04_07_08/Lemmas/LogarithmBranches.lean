module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import OSR.Core.Rule
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.MiscellaneousTrigonometric

@[expose] public section
noncomputable section

/-! # Section 4.7.8: sin and cos of the logarithm of a monomial, and the condition that its branch doesn't matter. -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section04_07_08.half_I_mul_neg_pi_mul_I : Complex.I/2 * (-((Real.pi:ℂ)*Complex.I)) = (Real.pi:ℂ)/2 := by
  rw [mul_neg,Toolkit.I_div_two_mul_pi_mul_I,neg_neg]

end

section
open OSR OSR.Calculus Filter Topology

/-- The extra guard is the period of the complex exponential; no imaginary literal is needed. -/
def Section04_07_08.conditionTrigOfLogHasNoMonodromy : Condition :=
  .or (.eq (.var "n") (.int 0))
    (.eq (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.const .pi)) (.app2 .mul (.var "b") (.var "d")))) (.int 1))

theorem Section04_07_08.hasDerivAt_sin_and_cos_of_log_monomial (a b c d t : ℂ) (j : ℤ) (hy : c*t^j ≠ 0)
    (guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(b*d))=1) :
    HasDerivAt (fun z => Complex.sin (d*(a+b*Complex.log (c*z^j))))
      (Complex.cos (d*(a+b*Complex.log (c*t^j)))*(d*(b*((j:ℂ)/t)))) t ∧
    HasDerivAt (fun z => Complex.cos (d*(a+b*Complex.log (c*z^j))))
      (-Complex.sin (d*(a+b*Complex.log (c*t^j)))*(d*(b*((j:ℂ)/t)))) t := by
  rcases guard with rfl | hg
  · simpa using And.intro (hasDerivAt_const t (Complex.sin (d*(a+b*Complex.log c))))
      (hasDerivAt_const t (Complex.cos (d*(a+b*Complex.log c))))
  by_cases hj : j=0
  · subst j
    simpa using And.intro (hasDerivAt_const t (Complex.sin (d*(a+b*Complex.log c))))
      (hasDerivAt_const t (Complex.cos (d*(a+b*Complex.log c))))
  have ht : t ≠ 0 := by rintro rfl; simp [zero_zpow j hj] at hy
  have hc : c ≠ 0 := by rintro rfl; simp at hy
  obtain ⟨k,hk⟩ := Toolkit.exists_int_mul_I_eq_of_exp_eq_one (b*d) hg
  obtain ⟨hs,hd⟩ := Toolkit.hasDerivAt_sin_cos_add_mul_log (d*a) (d*b) _ k (by simpa [mul_comm d b] using hk) hy
  have hM := (hasDerivAt_zpow j t (Or.inl ht)).const_mul c
  have algebra (z : ℂ) : z * (d*b/(c*t^j)) * (c*((j:ℂ)*t^(j-1))) = z*(d*(b*((j:ℂ)/t))) := by
    rw [zpow_sub_one₀ ht]
    field_simp [hc,ht,zpow_ne_zero j ht]
  simp only [mul_add,mul_assoc] at *
  constructor
  · exact (hs.comp t hM).congr_deriv (by simpa only [mul_assoc] using algebra (Complex.cos _))
  · exact (hd.comp t hM).congr_deriv (by simpa only [mul_assoc] using algebra (-Complex.sin _))

end

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem Section04_07_08.complex_zpow_add_one (A : ℂ) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A^(k+1) = A^k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast, pow_succ]

theorem Section04_07_08.mul_div_cancel_of_monomial_ne_zero (c t : ℂ) (j : ℤ) (h : c*t^j ≠ 0) : t*((j:ℂ)/t)=j := by
  by_cases ht : t = 0
  · subst t
    by_cases hj : j = 0
    · simp [hj]
    · simp [zero_zpow j hj] at h
  · field_simp

end

end OSR.Rubi
