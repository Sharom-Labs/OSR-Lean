module

public import OSR.FractionalPower.Semantics
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # A predicate depends only on the values of its variables -/

namespace OSR.Toolkit

open OSR OSR.FractionalPower

variable {α : Type} [Field α] {I : FieldInterpretation α} {P : PowerExtension I} {ρ ρ' : String → α}

theorem evalBodiesAsFunctionsWithPowers_and_definedSomewhereWithPowers_congr (x : String) : ∀ {b : Expr},
    (∀ n ∈ b.varList, ρ n = ρ' n) → evalBodiesAsFunctionsWithPowers I P ρ x b = evalBodiesAsFunctionsWithPowers I P ρ' x b ∧
      (DefinedSomewhereWithPowers I P ρ x b ↔ DefinedSomewhereWithPowers I P ρ' x b)
  | .cons b bs, h => by
    obtain ⟨h1, h2⟩ := evalBodiesAsFunctionsWithPowers_and_definedSomewhereWithPowers_congr (b := bs) x
      fun n hn => h n (List.mem_append_right _ hn)
    have h0 : ∀ v, _ := fun v => evalWithPowers_and_definedWithPowers_congr I P b (ρ := Function.update ρ x v)
      (ρ' := Function.update ρ' x v) fun n hn => by
        by_cases hnx : n = x
        · subst hnx; simp
        · rw [Function.update_of_ne hnx, Function.update_of_ne hnx]; exact h n (List.mem_append_left _ hn)
    simp only [evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, h1, h2, fun v => (h0 v).1.1, fun v => (h0 v).2.1, and_self]
  | .var _, _ | .int _, _ | .const _, _ | .app1 _ _, _ | .app2 _ _ _, _ | .pow _ _, _ | .nil, _ | .head _ _, _ | .fn _ _, _
  | .bind _ _ _ _, _ => ⟨rfl, Iff.rfl⟩

theorem conditionHoldsWithPowers_pred_congr {s : OpenMathSymbol} {x : String} {b a : Expr}
    (hb : ∀ n ∈ b.varList, ρ n = ρ' n) (ha : ∀ n ∈ a.varList, ρ n = ρ' n) :
    ConditionHoldsWithPowers I P ρ (.pred s x b a) ↔ ConditionHoldsWithPowers I P ρ' (.pred s x b a) := by
  obtain ⟨h1, h2⟩ := evalBodiesAsFunctionsWithPowers_and_definedSomewhereWithPowers_congr (I := I) (P := P) x hb
  obtain ⟨⟨-, h3⟩, -, h4⟩ := evalWithPowers_and_definedWithPowers_congr I P a ha
  simp only [ConditionHoldsWithPowers, h1, h2, h3, h4]

end OSR.Toolkit
