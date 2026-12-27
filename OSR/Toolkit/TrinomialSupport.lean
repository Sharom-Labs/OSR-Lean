module

public import OSR.Interp
import OSR.SymbolicDerivative.IntervalBounds

@[expose] public section
noncomputable section

/-! Support for the trinomial proofs of section 1.2.3, with their global `simp` lemmas. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative

def leftSummandOrSelfInTrinomialSupport : Expr → Expr
  | .app2 .add E _ => E
  | E => E

def leftFactorOfRightSummandOrOneInTrinomialSupport : Expr → Expr
  | .app2 .add _ (.app2 .mul K _) => K
  | _ => .int 1

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative

theorem real_zpow_add_neg_one_mul (t : ℝ) (n : ℤ) (hn : n ≠ 0) (ht : n < 0 → t ≠ 0) :
    t ^ (n + -1) * t = t ^ n := by
  by_cases h : t = 0
  · subst t
    simp [zero_zpow _ hn]
  · simpa using (zpow_add_one₀ h (n + -1)).symm

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative

@[simp] theorem real_toInt?_neg_one : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by
  simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)

@[simp] theorem real_toInt?_two : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by
  simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2

@[simp] theorem real_toInt?_neg_two : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by
  simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)

theorem zpow_two_mul_sub_one_eq_mul (x : ℝ) (n : ℤ) : x^(2*n-1) = x^(n-1)*x^n := by
  by_cases h : x = 0
  · subst x
    by_cases hn : n = 0
    · simp [hn]
    · simp [zero_zpow _ hn, zero_zpow _ (show 2*n-1 ≠ 0 by omega)]
  · rw [← zpow_add₀ h, show n-1+n = 2*n-1 by omega]

end

end OSR.Toolkit
