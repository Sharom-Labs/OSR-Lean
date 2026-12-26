module

public import Mathlib.Basic.Real.Basic
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Section 7.3.2: a product of an integer, a power of `d t`, and a power of `t`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

theorem Section07_03_02.intCast_mul_scaled_zpow_mul_zpow_sub_one (d t : ℝ) (m n : ℤ) (hd : d ≠ 0) (hm : m<0 → t≠0) (hn : n<0 → t≠0) :
    (n:ℝ)*(d*t)^(m+1)*t^(n-1) = (n:ℝ)*d*(d^n)⁻¹*(d*t)^(m+n) := by
  by_cases ht : t = 0
  · subst t
    have hm' : 0 ≤ m := by by_contra! h; exact hm h rfl
    have hn' : 0 ≤ n := by by_contra! h; exact hn h rfl
    rcases eq_or_ne n 0 with rfl | h
    · simp
    · simp [zero_zpow _ (show m+1 ≠ 0 by omega), zero_zpow _ (show m+n ≠ 0 by omega)]
  · rw [mul_zpow, mul_zpow, zpow_add₀ hd m 1, zpow_add₀ hd m n, zpow_one]
    have he := (zpow_add₀ ht (m+1) (n-1)).symm
    rw [show m+1+(n-1)=m+n by omega] at he
    have hdn := zpow_ne_zero n hd
    rw [← he]
    field_simp [hdn]

end

end OSR.Rubi
