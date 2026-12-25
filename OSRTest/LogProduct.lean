module

-- SPDX-License-Identifier: MIT
import OSR.Algebra

@[expose] public section

/-! Application tests for the real rule `algebra.log.ln_mul`. -/

namespace OSRTest.LogProduct

open OSR

private def assignment (x y : ℝ) (name : String) : ℝ := if name = "a" then x else y

private def Guards (x y : ℝ) : Prop :=
  ∀ c ∈ Algebra.lnMul.conditions, c.Holds FieldInterpretation.real (assignment x y)

private theorem guards_iff (x y : ℝ) : Guards x y ↔ 0 < x ∧ 0 < y := by
  simp [Guards, Algebra.lnMul, Condition.Holds, Defined, eval, FieldInterpretation.real, assignment]

-- Apply the catalog theorem with its actual guards and its source-domain premise.
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Defined FieldInterpretation.real (assignment x y) Algebra.lnMul.rhs ∧
      Real.log (x * y) = Real.log x + Real.log y := by
  have source : Defined FieldInterpretation.real (assignment x y) Algebra.lnMul.lhs :=
    ⟨⟨trivial, trivial⟩, mul_pos hx hy⟩
  exact Algebra.lnMul_real (assignment x y) ((guards_iff x y).mpr ⟨hx, hy⟩) source

-- Knowing only that the first factor is positive leaves the second guard open.
example : ¬ Guards 1 0 := by simp [guards_iff]

-- Dropping the guards can lose definedness even when the evaluated values agree.
example :
    Defined FieldInterpretation.real (assignment (-1) (-1)) Algebra.lnMul.lhs ∧
    ¬ Defined FieldInterpretation.real (assignment (-1) (-1)) Algebra.lnMul.rhs ∧
    eval FieldInterpretation.real (assignment (-1) (-1)) Algebra.lnMul.lhs =
      eval FieldInterpretation.real (assignment (-1) (-1)) Algebra.lnMul.rhs := by
  norm_num [Algebra.lnMul, Defined, eval, FieldInterpretation.real, assignment, Real.log_neg_eq_log]

end OSRTest.LogProduct
