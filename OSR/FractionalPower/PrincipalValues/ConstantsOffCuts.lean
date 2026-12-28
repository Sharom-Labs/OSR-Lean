module

public import OSR.FractionalPower.PrincipalValues.Laws
public import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# Constants that the conditions keep off their cuts

A condition such as `b² - 4 a c > 0` keeps the constant under a root off the cut, also where the root writes it in another way.  Then the
old statement of the rule is the new one (`holdsForAllExponentsWithHeads_of_constants_off_cut`).
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- The constant radicands and the constant bases of powers, without positive integers and integer powers: where they are off the cut
or 0, the old and the new domain agree.  An inverse function of a constant other than `ln` puts `-1` in the list, which is on the
cut: the lemmas with this list do not cover it, and `CalculusRule.keepsConstants` does. -/
def _root_.OSR.Expr.constantBases (varying : List String) : Expr → List Expr
  | .var _ | .int _ | .const _ | .nil => []
  | .app1 o a => (if o.isUndefinedOnCut && !a.variesWith varying then [.int (-1)] else []) ++ a.constantBases varying
  | .head _ a | .fn _ a | .bind _ _ _ a => a.constantBases varying
  | .app2 .root a b => (if a.variesWith varying || a.isPositiveInteger then [] else [a]) ++
      (a.constantBases varying ++ b.constantBases varying)
  | .app2 _ a b | .cons a b => a.constantBases varying ++ b.constantBases varying
  | .pow a p => (if a.variesWith varying || a.isPositiveInteger || p.isIntegerTerm then [] else [a]) ++
      (a.constantBases varying ++ p.constantBases varying)

/-- `Expr.constantBases` of the terms of a condition. -/
def _root_.OSR.Condition.constantBases : Condition → List Expr
  | .ne a b | .gt a b | .eq a b | .ge a b => a.constantBases [] ++ b.constantBases []
  | .int a | .nint a | .rat a | .nrat a | .defined a => a.constantBases []
  | .pred _ x b a => a.constantBases [] ++ b.constantBases [x]
  | .or c d => c.constantBases ++ d.constantBases

/-- The constant bases of the integrand, the conditions, the cuts, and the excluded expressions. -/
def _root_.OSR.Calculus.CalculusRule.constantBases (r : CalculusRule) : List Expr :=
  r.conditions.flatMap Condition.constantBases ++ (r.body.constantBases r.varyingVariables ++
    (r.offCutComplex.flatMap (Expr.constantBases r.varyingVariables) ++ r.excluded.flatMap (Expr.constantBases r.varyingVariables)))

section

variable {E : HeadInterpretation ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

theorem definedWithPowers_of_constantBases {varying : List String} {ρ : String → ℂ} (e : Expr) :
    (∀ q ∈ e.constantBases varying, evalWithPowers J Q ρ q ∈ Complex.slitPlane ∨ evalWithPowers J Q ρ q = 0) →
      (HasValueOffCuts J Q .complex varying ρ e → DefinedWithPowers J Q ρ e) ∧
      (ArgumentsHaveValuesOffCuts J Q .complex varying ρ e → DefinedArgumentsWithPowers J Q ρ e) := by
  have L := PrincipalValueLaws.complexWithHeads E
  induction e with
  | var | int | const | nil => simp [DefinedWithPowers, HasValueOffCuts, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]
  | app1 o a ih =>
    intro h
    have ha := (ih fun q hq => h q (List.mem_append_right _ hq)).1
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    by_cases hc : (o.isUndefinedOnCut && !a.variesWith varying) = true
    · have h1 := h (.int (-1)) (List.mem_append_left _ (by simp [hc]))
      simp [evalWithPowers, Complex.mem_slitPlane_iff] at h1
      exact absurd h1 (by norm_num)
    · cases hv : a.variesWith varying
      · have ho : o.isUndefinedOnCut = false := by simpa [hv] using hc
        cases o <;> simp only [HasValueOffCuts, DefinedWithPowers, hv] <;> first
          | exact ha
          | exact And.imp_left ha
          | exact And.imp ha (L.fn_of_not_isUndefinedOnCut _ _ ho)
          | cases ho
      · cases o <;> simp only [HasValueOffCuts, DefinedWithPowers, hv] <;> first | exact ha | exact And.imp_left ha
  | app2 o a b iha ihb =>
    intro h
    have h' : ∀ q ∈ a.constantBases varying ++ b.constantBases varying,
        evalWithPowers J Q ρ q ∈ Complex.slitPlane ∨ evalWithPowers J Q ρ q = 0 := fun q hq =>
      h q (by cases o <;> first | exact hq | exact List.mem_append_right _ hq)
    have ha := (iha fun q hq => h' q (List.mem_append_left _ hq)).1
    have hb := (ihb fun q hq => h' q (List.mem_append_right _ hq)).1
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases o with
    | root =>
      simp only [HasValueOffCuts, DefinedWithPowers]
      refine And.imp ha (And.imp hb fun h2 => ?_)
      cases hc : a.variesWith varying with
      | true => simpa only [hc] using h2
      | false =>
        simp only [hc] at h2
        by_cases hp : a.isPositiveInteger = true
        · obtain ⟨k, hk, he⟩ := exists_pos_of_isPositiveInteger (I := J) (P := Q) (env := ρ) hp
          rw [he] at h2 ⊢
          exact L.root_of_pos k _ hk h2
        · exact ⟨h2, h a (List.mem_append_left _ (by simp [hc, hp]))⟩
    | _ => simp only [HasValueOffCuts, DefinedWithPowers]; first | exact And.imp ha hb | exact And.imp ha (And.imp_left hb)
  | pow a p iha ihp =>
    intro h
    have ha := (iha fun q hq => h q (List.mem_append_right _ (List.mem_append_left _ hq))).1
    have hb := (ihp fun q hq => h q (List.mem_append_right _ (List.mem_append_right _ hq))).1
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    simp only [HasValueOffCuts, DefinedWithPowers]
    refine And.imp ha (And.imp hb (Or.imp_right fun h0 => ?_))
    cases hc : a.variesWith varying with
    | true => simpa only [hc] using h0
    | false =>
      simp only [hc] at h0
      by_cases hp : a.isPositiveInteger = true
      · obtain ⟨k, hk, he⟩ := exists_pos_of_isPositiveInteger (I := J) (P := Q) (env := ρ) hp
        rw [he]
        exact L.pow_of_pos k _ hk
      · by_cases hi : p.isIntegerTerm = true
        · obtain ⟨k, hk⟩ := exists_evalWithPowers_eq_intCast (I := J) (P := Q) (env := ρ) hi
          rw [hk] at h0 ⊢
          exact L.pow_int _ k h0
        · exact .inl ((h a (List.mem_append_left _ (by simp [hc, hp, hi]))).resolve_right h0)
  | cons a b iha ihb =>
    intro h
    exact ⟨by simp [HasValueOffCuts], by
      simp only [ArgumentsHaveValuesOffCuts, DefinedArgumentsWithPowers]
      exact And.imp (iha fun q hq => h q (List.mem_append_left _ hq)).1 (ihb fun q hq => h q (List.mem_append_right _ hq)).2⟩
  | head s a ih | fn s a ih =>
    intro h
    exact ⟨by simp only [HasValueOffCuts, DefinedWithPowers]; exact And.imp_left (ih h).2, by simp [ArgumentsHaveValuesOffCuts]⟩
  | bind s x b a _ ih =>
    intro h
    exact ⟨by simp only [HasValueOffCuts, DefinedWithPowers]; exact And.imp_left (ih h).2, by simp [ArgumentsHaveValuesOffCuts]⟩

theorem mem_constantBases_undefinedOnBranchCutsOf {varying : List String} {F q : Expr} : ∀ {es : List Expr},
    q ∈ (undefinedOnBranchCutsOf F es).constantBases varying →
      q ∈ F.constantBases varying ∨ q ∈ es.flatMap (Expr.constantBases varying) ∨ ∃ e ∈ es, e.variesWith varying = false
  | [], h => .inl h
  | e :: es, h => by
    simp only [undefinedOnBranchCutsOf, Expr.constantBases, List.mem_append, List.not_mem_nil, or_false, false_or] at h
    rcases h with h | h | h
    · rcases mem_constantBases_undefinedOnBranchCutsOf h with h | h | ⟨e', h, h'⟩
      · exact .inl h
      · exact .inr (.inl (by simp [h]))
      · exact .inr (.inr ⟨e', by simp [h], h'⟩)
    · split at h
      · cases h
      · next hv => exact .inr (.inr ⟨e, by simp, by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hv; exact hv.1.1⟩)
    · exact .inr (.inl (by simp [h]))

theorem mem_constantBases_undefinedAtZerosOf {varying : List String} {F q : Expr} : ∀ {es : List Expr},
    q ∈ (undefinedAtZerosOf F es).constantBases varying → q ∈ F.constantBases varying ∨ q ∈ es.flatMap (Expr.constantBases varying)
  | [], h => .inl h
  | e :: es, h => by
    simp only [undefinedAtZerosOf, Expr.constantBases, Expr.isIntegerTerm, Bool.or_true, if_true, List.nil_append, List.mem_append,
      List.not_mem_nil, or_false, false_or] at h
    rcases h with h | h
    · exact (mem_constantBases_undefinedAtZerosOf h).imp_right fun h => by simp [h]
    · exact .inr (by simp [h])

theorem variesWith_of_mem_constantBases {varying : List String} {q : Expr} :
    ∀ e : Expr, q ∈ e.constantBases varying → q.variesWith varying = false
  | .var _, h | .int _, h | .const _, h | .nil, h => by cases h
  | .app1 _ a, h => (List.mem_append.1 h).elim (fun h => by
      split at h
      · obtain rfl := List.mem_singleton.1 h
        simp [Expr.variesWith, Expr.varList]
      · cases h) (variesWith_of_mem_constantBases a)
  | .head _ a, h | .fn _ a, h | .bind _ _ _ a, h => variesWith_of_mem_constantBases a h
  | .app2 o a b, h => by
    have key : q ∈ a.constantBases varying ++ b.constantBases varying → q.variesWith varying = false := fun h =>
      (List.mem_append.1 h).elim (variesWith_of_mem_constantBases a) (variesWith_of_mem_constantBases b)
    cases o with
    | root =>
      refine (List.mem_append.1 h).elim (fun h => ?_) key
      split at h
      · cases h
      · next hv => simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hv; exact List.mem_singleton.1 h ▸ hv.1
    | _ => exact key h
  | .cons a b, h => (List.mem_append.1 h).elim (variesWith_of_mem_constantBases a) (variesWith_of_mem_constantBases b)
  | .pow a p, h => by
    refine (List.mem_append.1 h).elim (fun h => ?_) fun h =>
      (List.mem_append.1 h).elim (variesWith_of_mem_constantBases a) (variesWith_of_mem_constantBases p)
    split at h
    · cases h
    · next hv => simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hv; exact List.mem_singleton.1 h ▸ hv.1.1

theorem mem_constantBases_of_mem_elements {varying : List String} {q e : Expr} : ∀ {b : Expr}, e ∈ b.elements →
    q ∈ e.constantBases varying → q ∈ b.constantBases varying
  | .cons b bs, he, hq => by
    rcases List.mem_cons.1 he with rfl | he
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ (mem_constantBases_of_mem_elements he hq)
  | .var _, he, _ | .int _, he, _ | .const _, he, _ | .app1 _ _, he, _ | .app2 _ _ _, he, _ | .pow _ _, he, _ | .nil, he, _
  | .head _ _, he, _ | .fn _ _, he, _ | .bind _ _ _ _, he, _ => by cases he

theorem conditionHoldsWithPowers_of_constantBases {ρ : String → ℂ} : ∀ {c : Condition},
    (∀ q ∈ c.constantBases, evalWithPowers J Q ρ q ∈ Complex.slitPlane ∨ evalWithPowers J Q ρ q = 0) →
      ConditionHoldsWithPrincipalValues J Q .complex ρ c →
      ConditionHoldsWithPowers J Q ρ c
  | .or _ _, h, hc => hc.imp
      (conditionHoldsWithPowers_of_constantBases fun q hq => h q (List.mem_append_left _ hq))
      (conditionHoldsWithPowers_of_constantBases fun q hq => h q (List.mem_append_right _ hq))
  | .ne a b, h, hc | .gt a b, h, hc | .eq a b, h, hc | .ge a b, h, hc =>
    ⟨(definedWithPowers_of_constantBases a fun q hq => h q (List.mem_append_left _ hq)).1 hc.1,
      (definedWithPowers_of_constantBases b fun q hq => h q (List.mem_append_right _ hq)).1 hc.2.1, hc.2.2⟩
  | .int a, h, hc | .nint a, h, hc | .rat a, h, hc | .nrat a, h, hc => ⟨(definedWithPowers_of_constantBases a h).1 hc.1, hc.2⟩
  | .defined a, h, hc => (definedWithPowers_of_constantBases a h).1 hc
  | .pred _ x b a, h, hc => by
    have hb := evalBodiesOffCuts_eq (I := J) (P := Q) (V := .complex) (env := ρ) (env' := ρ) (x := x) (b := b) fun e he v =>
      ⟨rfl, (definedWithPowers_of_constantBases e fun q hq => by
          have hv := variesWith_of_mem_constantBases e hq
          have hn : ∀ n ∈ q.varList, Function.update ρ x v n = ρ n := fun n hn => Function.update_of_ne (fun hnx => by
            simp only [Expr.variesWith, List.any_eq_false] at hv
            exact hv n hn (by simp [hnx])) _ _
          have hq' := (OSR.Toolkit.evalWithPowers_and_definedWithPowers_congr J Q q hn).1.1
          rw [hq']
          exact h q (List.mem_append_right _ (mem_constantBases_of_mem_elements he hq))).1,
        hasValueOffCuts_of_definedWithPowers (PrincipalValueLaws.complexWithHeads E) _⟩
    simp only [ConditionHoldsWithPrincipalValues, hb.1, hb.2] at hc
    exact ⟨(definedWithPowers_of_constantBases a fun q hq => h q (List.mem_append_left _ hq)).2 hc.1, hc.2⟩

end

end OSR.FractionalPower
