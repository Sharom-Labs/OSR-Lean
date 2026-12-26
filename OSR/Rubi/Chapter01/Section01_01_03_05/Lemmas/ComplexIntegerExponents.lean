module

public import OSR.Interp
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Section 1.1.3.5: the exponents `k + 1` and `k - 1` over the complex numbers. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative
open Filter Topology

theorem Section01_01_03_05.complex_zpow_add_one (x : ℂ) (k : ℤ) (h : x ≠ 0 ∨ 0 ≤ k) : x^(k+1) = x^k*x := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by simp, zpow_natCast, zpow_natCast, pow_succ]

theorem Section01_01_03_05.complex_toInt_sub_one (k : ℤ) : FieldInterpretation.complex.toInt? ((k : ℂ) + -1) = some (k + -1) :=
  (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp)

theorem Section01_01_03_05.complex_toInt_add_one (k : ℤ) : FieldInterpretation.complex.toInt? ((k : ℂ) + 1) = some (k + 1) :=
  (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp)

end

end OSR.Rubi
