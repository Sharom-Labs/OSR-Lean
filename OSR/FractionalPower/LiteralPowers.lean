module

public import OSR.FractionalPower.Toolkit

@[expose] public section

/-!
# Predicates whose powers have literal exponents

`ConditionHoldsWithPowers` reads the functions of a predicate with the powers of the extension.  If every exponent in
them is an integer literal, as in `1/u` or `x^2`, that is the reading with integer powers
(`conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents`).
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus

/-- Every exponent of `e`, outside the functions of a binder, is an integer literal. -/
def hasOnlyIntegerLiteralExponents : Expr → Bool
  | .var _ | .int _ | .const _ | .nil => true
  | .app1 _ a | .head _ a | .fn _ a | .bind _ _ _ a => hasOnlyIntegerLiteralExponents a
  | .app2 _ a b | .cons a b => hasOnlyIntegerLiteralExponents a && hasOnlyIntegerLiteralExponents b
  | .pow a (.int _) => hasOnlyIntegerLiteralExponents a
  | .pow _ _ => false

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (K : PowerDerivativeLaws I P) (ρ : String → 𝕜) : ∀ {e : Expr}, hasOnlyIntegerLiteralExponents e = true →
    (evalWithPowers I P ρ e = eval I ρ e ∧ evalArgumentsWithPowers I P ρ e = evalArguments I ρ e) ∧
      (DefinedWithPowers I P ρ e ↔ Defined I ρ e) ∧ (DefinedArgumentsWithPowers I P ρ e ↔ DefinedArguments I ρ e)
  | .var _, _ | .int _, _ | .nil, _ => ⟨⟨rfl, rfl⟩, Iff.rfl, Iff.rfl⟩
  | .const c, _ => ⟨⟨by cases c; rfl, rfl⟩, Iff.rfl, Iff.rfl⟩
  | .app1 o a, h => by
    obtain ⟨⟨h₁, -⟩, h₂, -⟩ := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K ρ (e := a) h
    refine ⟨⟨?_, rfl⟩, ?_, Iff.rfl⟩ <;> cases o <;> simp only [evalWithPowers, eval, DefinedWithPowers, Defined, h₁, h₂]
  | .app2 o a b, h => by
    simp only [hasOnlyIntegerLiteralExponents, Bool.and_eq_true] at h
    obtain ⟨⟨h₁, -⟩, h₂, -⟩ := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K ρ h.1
    obtain ⟨⟨h₃, -⟩, h₄, -⟩ := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K ρ h.2
    refine ⟨⟨?_, rfl⟩, ?_, Iff.rfl⟩ <;> cases o <;>
      simp only [evalWithPowers, eval, DefinedWithPowers, Defined, h₁, h₂, h₃, h₄]
  | .cons a b, h => by
    simp only [hasOnlyIntegerLiteralExponents, Bool.and_eq_true] at h
    obtain ⟨⟨h₁, -⟩, h₂, -⟩ := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K ρ h.1
    obtain ⟨⟨-, h₃⟩, -, h₄⟩ := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K ρ h.2
    exact ⟨⟨rfl, by simp only [evalArgumentsWithPowers, evalArguments, h₁, h₃]⟩, Iff.rfl,
      by simp only [DefinedArgumentsWithPowers, DefinedArguments, h₂, h₄]⟩
  | .head s a, h | .fn s a, h | .bind s _ _ a, h => by
    obtain ⟨⟨-, h₁⟩, -, h₂⟩ := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K ρ (e := a) h
    exact ⟨⟨by simp only [evalWithPowers, eval, h₁], rfl⟩, by simp only [DefinedWithPowers, Defined, h₁, h₂], Iff.rfl⟩
  | .pow a (.int n), h => by
    obtain ⟨⟨h₁, -⟩, h₂, -⟩ := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K ρ (e := a) h
    have hn : I.toInt? (n : 𝕜) = some n := (I.toInt?_eq _ _).2 rfl
    refine ⟨⟨by simp only [evalWithPowers, eval, h₁, hn, K.pow_int], rfl⟩, ?_, Iff.rfl⟩
    simp only [DefinedWithPowers, Defined, h₁, h₂, evalWithPowers, eval, Expr.closed, true_and]
    exact and_congr_right fun _ => or_iff_left_of_imp fun h' => ⟨n, hn, fun _ => K.ne_zero _ _ h'⟩

/-- The functions of a predicate, read with integer powers. -/
theorem evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (K : PowerDerivativeLaws I P) (ρ : String → 𝕜) (x : String) : ∀ {b : Expr},
    hasOnlyIntegerLiteralExponents b = true → evalBodiesAsFunctionsWithPowers I P ρ x b = evalBodiesAsFunctions I ρ x b
  | .cons a b, h => by
    simp only [hasOnlyIntegerLiteralExponents, Bool.and_eq_true] at h
    have hd := fun v => propext (evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K (Function.update ρ x v) h.1).2.1
    simp only [evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, (evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _ h.1).1.1, hd, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K ρ x h.2]
  | .var _, _ | .int _, _ | .const _, _ | .nil, _ | .app1 _ _, _ | .app2 _ _ _, _ | .pow _ _, _
  | .head _ _, _ | .fn _ _, _ | .bind _ _ _ _, _ => rfl

/-- The functions of a predicate have a value somewhere, read with integer powers. -/
theorem definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (K : PowerDerivativeLaws I P) (ρ : String → 𝕜) (x : String) : ∀ {b : Expr},
    hasOnlyIntegerLiteralExponents b = true → (DefinedSomewhereWithPowers I P ρ x b ↔ DefinedSomewhere I ρ x b)
  | .cons a b, h => by
    simp only [hasOnlyIntegerLiteralExponents, Bool.and_eq_true] at h
    simp only [DefinedSomewhereWithPowers, DefinedSomewhere, (evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _ h.1).2.1,
      definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K ρ x h.2]
  | .var _, _ | .int _, _ | .const _, _ | .nil, _ | .app1 _ _, _ | .app2 _ _ _, _ | .pow _ _, _
  | .head _ _, _ | .fn _ _, _ | .bind _ _ _ _, _ => Iff.rfl

/-- A predicate condition whose functions have literal exponents, read with integer powers. -/
theorem conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents (K : PowerDerivativeLaws I P) {env : String → 𝕜} {s : OpenMathSymbol} {x : String}
    {b a : Expr} (hb : hasOnlyIntegerLiteralExponents b = true) :
    ConditionHoldsWithPowers I P env (.pred s x b a) ↔ DefinedArgumentsWithPowers I P env a ∧ DefinedSomewhere I env x b ∧
      I.ext.pred s (evalBodiesAsFunctions I env x b) (evalArgumentsWithPowers I P env a) := by
  simp only [ConditionHoldsWithPowers, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K env x hb, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K env x hb]

end OSR.FractionalPower
