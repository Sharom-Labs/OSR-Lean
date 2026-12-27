module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import OSR.Core.Calculus
import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Derivatives of an integer power and of the logarithm of a monomial. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open Filter Topology
variable {K : Type*} [NontriviallyNormedField K]

theorem hasDerivAt_zpow_succ {u : K → K} {u' t : K} (hu : HasDerivAt u u' t) (j : ℤ)
    (defined : j < 0 → u t ≠ 0) :
    HasDerivAt (fun z => u z ^ (j+1)) (((j:K)+1)*u t^j*u') t := by
  have domain : u t ≠ 0 ∨ 0≤j+1 := by
    by_cases h : j<0
    · exact Or.inl (defined h)
    · exact Or.inr (by omega)
  apply ((hasDerivAt_zpow (j+1) (u t) domain).comp t hu).congr_deriv
  rw [add_sub_cancel_right]
  push_cast
  rfl

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- `d/dw log(c wⁿ) = n/t` where `c tⁿ > 0` (at `t = 0` this forces `n = 0`). -/
theorem hasDerivAt_log_monomial (c t : ℝ) (n : ℤ) (h : 0 < c * t ^ n) :
    HasDerivAt (fun w => Real.log (c * w ^ n)) ((n : ℝ) / t) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hn : n = 0 := by
      by_contra hn
      rw [zero_zpow n hn, mul_zero] at h
      exact lt_irrefl 0 h
    subst hn
    simpa using hasDerivAt_const (0 : ℝ) (Real.log c)
  · have hc : c ≠ 0 := by rintro rfl; simp at h
    have := ((hasDerivAt_zpow n t (Or.inl ht)).const_mul c).log h.ne'
    convert this using 1
    rw [zpow_sub_one₀ ht]
    field_simp

/-- `t (n/t) = n` where `c tⁿ > 0`. -/
theorem mul_intCast_div_self_of_monomial_pos (c t : ℝ) (n : ℤ) (h : 0 < c * t ^ n) :
    t * ((n : ℝ) / t) = n := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hn : n = 0 := by
      by_contra hn
      rw [zero_zpow n hn, mul_zero] at h
      exact lt_irrefl 0 h
    simp [hn]
  · field_simp

end

section
open OSR OSR.Calculus

theorem real_exp_intCast_mul (k:ℤ) (w:ℝ) : Real.exp ((k:ℝ)*w) = Real.exp w ^ k := by
  apply Complex.ofReal_injective
  push_cast
  rw [Complex.exp_int_mul]

end

end OSR.Toolkit
