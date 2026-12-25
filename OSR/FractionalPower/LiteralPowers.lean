module

public import OSR.FractionalPower.Toolkit

@[expose] public section

/-!
# Predicates whose powers have literal exponents

`CondF` reads the functions of a predicate with the powers of the extension.  If every exponent in
them is an integer literal, as in `1/u` or `x^2`, that is the reading with integer powers
(`condF_pred_literal`).
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus

/-- Every exponent of `e`, outside the functions of a binder, is an integer literal. -/
def literalPowers : Expr → Bool
  | .var _ | .int _ | .const _ | .nil => true
  | .app1 _ a | .head _ a | .fn _ a | .bind _ _ _ a => literalPowers a
  | .app2 _ a b | .cons a b => literalPowers a && literalPowers b
  | .pow a (.int _) => literalPowers a
  | .pow _ _ => false

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem literalPowers_and (K : PowerCalc I P) (ρ : String → 𝕜) : ∀ {e : Expr}, literalPowers e = true →
    (evalF I P ρ e = eval I ρ e ∧ evalArgsF I P ρ e = evalArgs I ρ e) ∧
      (DefinedF I P ρ e ↔ Defined I ρ e) ∧ (DefinedArgsF I P ρ e ↔ DefinedArgs I ρ e)
  | .var _, _ | .int _, _ | .nil, _ => ⟨⟨rfl, rfl⟩, Iff.rfl, Iff.rfl⟩
  | .const c, _ => ⟨⟨by cases c; rfl, rfl⟩, Iff.rfl, Iff.rfl⟩
  | .app1 o a, h => by
    obtain ⟨⟨h₁, -⟩, h₂, -⟩ := literalPowers_and K ρ (e := a) h
    refine ⟨⟨?_, rfl⟩, ?_, Iff.rfl⟩ <;> cases o <;> simp only [evalF, eval, DefinedF, Defined, h₁, h₂]
  | .app2 o a b, h => by
    simp only [literalPowers, Bool.and_eq_true] at h
    obtain ⟨⟨h₁, -⟩, h₂, -⟩ := literalPowers_and K ρ h.1
    obtain ⟨⟨h₃, -⟩, h₄, -⟩ := literalPowers_and K ρ h.2
    refine ⟨⟨?_, rfl⟩, ?_, Iff.rfl⟩ <;> cases o <;>
      simp only [evalF, eval, DefinedF, Defined, h₁, h₂, h₃, h₄]
  | .cons a b, h => by
    simp only [literalPowers, Bool.and_eq_true] at h
    obtain ⟨⟨h₁, -⟩, h₂, -⟩ := literalPowers_and K ρ h.1
    obtain ⟨⟨-, h₃⟩, -, h₄⟩ := literalPowers_and K ρ h.2
    exact ⟨⟨rfl, by simp only [evalArgsF, evalArgs, h₁, h₃]⟩, Iff.rfl,
      by simp only [DefinedArgsF, DefinedArgs, h₂, h₄]⟩
  | .head s a, h | .fn s a, h | .bind s _ _ a, h => by
    obtain ⟨⟨-, h₁⟩, -, h₂⟩ := literalPowers_and K ρ (e := a) h
    exact ⟨⟨by simp only [evalF, eval, h₁], rfl⟩, by simp only [DefinedF, Defined, h₁, h₂], Iff.rfl⟩
  | .pow a (.int n), h => by
    obtain ⟨⟨h₁, -⟩, h₂, -⟩ := literalPowers_and K ρ (e := a) h
    have hn : I.toInt? (n : 𝕜) = some n := (I.toInt?_eq _ _).2 rfl
    refine ⟨⟨by simp only [evalF, eval, h₁, hn, K.pow_int], rfl⟩, ?_, Iff.rfl⟩
    simp only [DefinedF, Defined, h₁, h₂, evalF, eval, Expr.closed, true_and]
    exact and_congr_right fun _ => or_iff_left_of_imp fun h' => ⟨n, hn, fun _ => K.ne_zero _ _ h'⟩

/-- The functions of a predicate, read with integer powers. -/
theorem evalFnsF_literal (K : PowerCalc I P) (ρ : String → 𝕜) (x : String) : ∀ {b : Expr},
    literalPowers b = true → evalFnsF I P ρ x b = evalFns I ρ x b
  | .cons a b, h => by
    simp only [literalPowers, Bool.and_eq_true] at h
    have hd := fun v => propext (literalPowers_and K (Function.update ρ x v) h.1).2.1
    simp only [evalFnsF, evalFns, (literalPowers_and K _ h.1).1.1, hd, evalFnsF_literal K ρ x h.2]
  | .var _, _ | .int _, _ | .const _, _ | .nil, _ | .app1 _ _, _ | .app2 _ _ _, _ | .pow _ _, _
  | .head _ _, _ | .fn _ _, _ | .bind _ _ _ _, _ => rfl

/-- The functions of a predicate have a value somewhere, read with integer powers. -/
theorem definedSomewhereF_literal (K : PowerCalc I P) (ρ : String → 𝕜) (x : String) : ∀ {b : Expr},
    literalPowers b = true → (DefinedSomewhereF I P ρ x b ↔ DefinedSomewhere I ρ x b)
  | .cons a b, h => by
    simp only [literalPowers, Bool.and_eq_true] at h
    simp only [DefinedSomewhereF, DefinedSomewhere, (literalPowers_and K _ h.1).2.1,
      definedSomewhereF_literal K ρ x h.2]
  | .var _, _ | .int _, _ | .const _, _ | .nil, _ | .app1 _ _, _ | .app2 _ _ _, _ | .pow _ _, _
  | .head _ _, _ | .fn _ _, _ | .bind _ _ _ _, _ => Iff.rfl

/-- A predicate condition whose functions have literal exponents, read with integer powers. -/
theorem condF_pred_literal (K : PowerCalc I P) {env : String → 𝕜} {s : OMSymbol} {x : String}
    {b a : Expr} (hb : literalPowers b = true) :
    CondF I P env (.pred s x b a) ↔ DefinedArgsF I P env a ∧ DefinedSomewhere I env x b ∧
      I.ext.pred s (evalFns I env x b) (evalArgsF I P env a) := by
  simp only [CondF, evalFnsF_literal K env x hb, definedSomewhereF_literal K env x hb]

end OSR.FractionalPower
