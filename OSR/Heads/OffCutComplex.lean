module

public import OSR.HeadSemantics

@[expose] public section

/-!
# The condition that a constant is off the cut

`osr1#off_cut_complex[λx. c]` (`Condition.pred`) for a term `c` without `x`: over ℂ, `c` is neither 0 nor a
negative real number.  Over ℝ it says nothing.

It is the same symbol as in the conditions that the exporter writes for `CalculusRule.offCutComplex`, and it says the
same: near the point, the function is defined and has values off the cut.  For a constant function the point does not
matter, so this can be a condition on the parameters.

A rule needs it where a radicand can become a constant.  `√(b x + c x²) = √x √(b + c x)` holds near every point where
both sides are off their cuts; for `c = 0` the constant `b` has to be off the cut, so the condition is
`c ≠ 0 ∨ osr1#off_cut_complex[λx. b]`.
-/

namespace OSR.Heads

/-- The symbol.  Its name is written here only; everything else refers to this definition. -/
def offCutComplexSymbol : OpenMathSymbol := ⟨"osr1", "off_cut_complex"⟩

/-- Over ℂ: the function is defined, and its values are in `Complex.slitPlane`. -/
def offCutComplexMeaning : HeadMeaning ℂ :=
  .predicate fun fs _ => match fs with
    | [u] => ∀ v, u.dom v ∧ u.val v ∈ Complex.slitPlane
    | _ => False

/-- Over ℝ the condition says nothing. -/
def offCutComplexMeaningReal : HeadMeaning ℝ := .predicate fun _ _ => True

noncomputable def offCutComplex : HeadSemantics :=
  { sym := offCutComplexSymbol, real := some offCutComplexMeaningReal, complex := some offCutComplexMeaning }

@[simp] theorem offCutComplex_real_isSome : offCutComplex.real.isSome = true := rfl

@[simp] theorem offCutComplex_complex_isSome : offCutComplex.complex.isSome = true := rfl

end OSR.Heads

/-- The condition that the constant term `c` is off the cut `(-∞, 0]` (`OSR.Heads.offCutComplex`). -/
def OSR.Condition.offCutComplex (c : OSR.Expr) (x : String := "x") : OSR.Condition :=
  .pred OSR.Heads.offCutComplexSymbol x (.cons c .nil) .nil
