module

public import OSR.FractionalPower.PrincipalValues.Laws

@[expose] public section

/-!
# What the statement with principal values leaves out

`hasValueOffCuts_iff`: a point is left out if the expression has a value there, and one of its roots and non-integer
powers that vary (`Expr.varyingPowers`) is on its cut.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {α : Type} [Field α]

section Values

variable {I : FieldInterpretation α} {P : PowerExtension I} {V : PrincipalDomain α}

/-- The roots and powers in the expression whose base varies. -/
def _root_.OSR.Expr.varyingPowers (varying : List String) : Expr → List Expr
  | .var _ | .int _ | .const _ | .nil => []
  | .app1 _ a | .head _ a | .fn _ a | .bind _ _ _ a => a.varyingPowers varying
  | .app2 o a b => (if o = .root ∧ a.variesWith varying = true then [.app2 .root a b] else []) ++
      (a.varyingPowers varying ++ b.varyingPowers varying)
  | .pow a e => (if a.variesWith varying = true then [.pow a e] else []) ++
      (a.varyingPowers varying ++ e.varyingPowers varying)
  | .cons a b => a.varyingPowers varying ++ b.varyingPowers varying

/-- The base of a root or power is off the cut, or the exponent is an integer. -/
def IsOffCut (I : FieldInterpretation α) (P : PowerExtension I) (env : String → α) : Expr → Prop
  | .app2 .root a b => I.rootDefined (evalWithPowers I P env a) (evalWithPowers I P env b)
  | .pow a e => (e.closed = true ∧ ∃ n, I.toInt? (evalWithPowers I P env e) = some n ∧ (n < 0 → evalWithPowers I P env a ≠ 0)) ∨
      P.powDefined (evalWithPowers I P env a) (evalWithPowers I P env e)
  | _ => True

private theorem and_iff_values_and_off_cuts {A A' B B' Q : Prop} : ((A ∧ A') ∧ (B ∧ B') ∧ Q) ↔ (A ∧ B ∧ Q) ∧ (A' ∧ B') := by tauto

private theorem and_iff_value_and_off_cut {A A' B B' S V : Prop} (h : S → V) :
    ((A ∧ A') ∧ (B ∧ B') ∧ S) ↔ (A ∧ B ∧ V) ∧ (S ∧ A' ∧ B') := by tauto

theorem hasValueOffCuts_iff_and (L : PrincipalValueLaws I P V) (varying : List String) (env : String → α) (e : Expr) :
    (HasValueOffCuts I P V varying env e ↔
      HasValueOffCuts I P V [] env e ∧ ∀ q ∈ e.varyingPowers varying, IsOffCut I P env q) ∧
    (ArgumentsHaveValuesOffCuts I P V varying env e ↔
      ArgumentsHaveValuesOffCuts I P V [] env e ∧ ∀ q ∈ e.varyingPowers varying, IsOffCut I P env q) := by
  have h0 : ∀ a : Expr, a.variesWith [] = false := fun a => by simp [Expr.variesWith]
  induction e with
  | var | int | const | nil => simp [HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.varyingPowers]
  | app1 o a ih =>
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases o <;> simp only [HasValueOffCuts, Expr.varyingPowers, ih.1] <;> exact and_right_comm
  | app2 o a b iha ihb =>
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases o with
    | root =>
      simp only [HasValueOffCuts, Expr.varyingPowers, iha.1, ihb.1, h0, true_and, List.mem_append, or_imp, forall_and]
      cases a.variesWith varying
      · simp only [Bool.false_eq_true, ite_false, List.not_mem_nil, false_imp_iff, implies_true, true_and]
        exact and_iff_values_and_off_cuts
      · simp only [ite_true, List.mem_singleton, forall_eq]
        exact and_iff_value_and_off_cut (L.root _ _)
    | div =>
      simp only [HasValueOffCuts, Expr.varyingPowers, iha.1, ihb.1, reduceCtorEq, false_and, ite_false,
        List.nil_append, List.mem_append, or_imp, forall_and]
      exact and_iff_values_and_off_cuts
    | _ =>
      simp only [HasValueOffCuts, Expr.varyingPowers, iha.1, ihb.1, reduceCtorEq, false_and, ite_false,
        List.nil_append, List.mem_append, or_imp, forall_and]
      exact and_and_and_comm
  | pow a e iha ihe =>
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    simp only [HasValueOffCuts, Expr.varyingPowers, iha.1, ihe.1, h0, List.mem_append, or_imp, forall_and]
    cases a.variesWith varying
    · simp only [Bool.false_eq_true, ite_false, List.not_mem_nil, false_imp_iff, implies_true, true_and]
      exact and_iff_values_and_off_cuts
    · simp only [ite_true, List.mem_singleton, forall_eq]
      exact and_iff_value_and_off_cut (Or.imp_right (L.pow _ _))
  | cons a r iha ihr =>
    refine ⟨by simp [HasValueOffCuts], ?_⟩
    simp only [ArgumentsHaveValuesOffCuts, Expr.varyingPowers, iha.1, ihr.2, List.mem_append, or_imp, forall_and]
    exact and_and_and_comm
  | head s a ih | fn s a ih =>
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    simp only [HasValueOffCuts, Expr.varyingPowers, ih.2]; exact and_right_comm
  | bind s x b a _ ih =>
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    simp only [HasValueOffCuts, Expr.varyingPowers, ih.2]; exact and_right_comm

/-- **What is left out.**  `HasValueOffCuts` says that `e` has a value, and that the roots and powers in it whose
base varies are off their cuts. -/
theorem hasValueOffCuts_iff (L : PrincipalValueLaws I P V) {varying : List String} {env : String → α} {e : Expr} :
    HasValueOffCuts I P V varying env e ↔
      HasValueOffCuts I P V [] env e ∧ ∀ q ∈ e.varyingPowers varying, IsOffCut I P env q :=
  (hasValueOffCuts_iff_and L varying env e).1

end Values

end OSR.FractionalPower
