module

public import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCuts

@[expose] public section

/-!
# Thin branch cuts when constants have principal values

The listed cuts are thin because their expressions are not constant in `x`.  This has nothing to do with the roots of constants
in the integrand, so they can be dropped: `cutsAreThin_of_parts` derives the first half of
`CalculusRule.HoldsOnDomainOffBranchCuts` from `BranchCutsAreThin` for the parts of the integrand that have no root of a
constant (`CalculusRule.partsWithoutConstantBases`).  For most rules `branchCutsAreThin_of_moves (by decide)` proves that.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The largest parts of an expression without a root or a non-integer power of a constant. -/
def _root_.OSR.Expr.partsWithoutConstantBases (varying : List String) : Expr → List Expr
  | .nil => []
  | .cons a b => a.partsWithoutConstantBases varying ++ b.partsWithoutConstantBases varying
  | .app1 o a => if a.hasNoConstantBases varying then [.app1 o a] else a.partsWithoutConstantBases varying
  | .app2 o a b => if (Expr.app2 o a b).hasNoConstantBases varying then [.app2 o a b] else
      a.partsWithoutConstantBases varying ++ b.partsWithoutConstantBases varying
  | .pow a p => if (Expr.pow a p).hasNoConstantBases varying then [.pow a p] else
      a.partsWithoutConstantBases varying ++ p.partsWithoutConstantBases varying
  | .head s a => if a.hasNoConstantBases varying then [.head s a] else a.partsWithoutConstantBases varying
  | .fn f a => if a.hasNoConstantBases varying then [.fn f a] else a.partsWithoutConstantBases varying
  | .bind s x b a => if a.hasNoConstantBases varying then [.bind s x b a] else a.partsWithoutConstantBases varying
  | e => [e]

/-- The sum of the expressions: it has a value where all of them have one. -/
def _root_.OSR.Expr.sumOf : List Expr → Expr
  | [] => .int 0
  | e :: es => .app2 .add e (Expr.sumOf es)

/-- The parts of the integrand without a root of a constant, as one expression. -/
def _root_.OSR.Calculus.CalculusRule.partsWithoutConstantBases (r : CalculusRule) : Expr :=
  .sumOf (r.body.partsWithoutConstantBases r.varyingVariables)

/-- The conditions without a root of a constant. -/
def _root_.OSR.Calculus.CalculusRule.conditionsWithoutConstantBases (r : CalculusRule) : List Condition :=
  r.conditions.filter Condition.hasNoConstantBases

section Parts

variable {α : Type} [Field α] {I : FieldInterpretation α} {P : PowerExtension I} {V : PrincipalDomain α} {ρ : String → α}

theorem definedWithPowers_sumOf {es : List Expr} : (∀ e ∈ es, DefinedWithPowers I P ρ e) → DefinedWithPowers I P ρ (.sumOf es) := by
  induction es with
  | nil => exact fun _ => trivial
  | cons e es ih => exact fun h => ⟨h e (List.mem_cons_self ..), ih fun e he => h e (List.mem_cons_of_mem _ he)⟩

theorem definedWithPowers_partsWithoutConstantBases (L : PrincipalValueLaws I P V) {varying : List String} (e : Expr) :
    (HasValueOffCuts I P V varying ρ e → ∀ q ∈ e.partsWithoutConstantBases varying, DefinedWithPowers I P ρ q) ∧
    (ArgumentsHaveValuesOffCuts I P V varying ρ e → ∀ q ∈ e.partsWithoutConstantBases varying, DefinedWithPowers I P ρ q) := by
  induction e with
  | var | int | const =>
    refine ⟨fun _ q hq => ?_, fun h => by simp [ArgumentsHaveValuesOffCuts] at h⟩
    obtain rfl := List.mem_singleton.1 hq
    exact trivial
  | nil => exact ⟨fun _ q hq => by simp [Expr.partsWithoutConstantBases] at hq, fun _ q hq => by simp [Expr.partsWithoutConstantBases] at hq⟩
  | app1 o a ih =>
    refine ⟨fun h q hq => ?_, fun h => by simp [ArgumentsHaveValuesOffCuts] at h⟩
    unfold Expr.partsWithoutConstantBases at hq
    split at hq
    · rename_i hb
      obtain rfl := List.mem_singleton.1 hq
      exact definedWithPowers_of_hasValueOffCuts L (e := .app1 o a) hb h
    · exact ih.1 (by cases o <;> simp only [HasValueOffCuts] at h <;> first | exact h | exact h.1) q hq
  | app2 o a b iha ihb =>
    refine ⟨fun h q hq => ?_, fun h => by simp [ArgumentsHaveValuesOffCuts] at h⟩
    unfold Expr.partsWithoutConstantBases at hq
    split at hq
    · rename_i hb
      obtain rfl := List.mem_singleton.1 hq
      exact definedWithPowers_of_hasValueOffCuts L hb h
    · have h' : HasValueOffCuts I P V varying ρ a ∧ HasValueOffCuts I P V varying ρ b := by
        cases o <;> simp only [HasValueOffCuts] at h <;> first | exact h | exact ⟨h.1, h.2.1⟩
      exact (List.mem_append.1 hq).elim (iha.1 h'.1 q) (ihb.1 h'.2 q)
  | pow a b iha ihb =>
    refine ⟨fun h q hq => ?_, fun h => by simp [ArgumentsHaveValuesOffCuts] at h⟩
    unfold Expr.partsWithoutConstantBases at hq
    split at hq
    · rename_i hb
      obtain rfl := List.mem_singleton.1 hq
      exact definedWithPowers_of_hasValueOffCuts L hb h
    · simp only [HasValueOffCuts] at h
      exact (List.mem_append.1 hq).elim (iha.1 h.1 q) (ihb.1 h.2.1 q)
  | cons a b iha ihb =>
    refine ⟨fun h => by simp [HasValueOffCuts] at h, fun h q hq => ?_⟩
    simp only [ArgumentsHaveValuesOffCuts] at h
    exact (List.mem_append.1 hq).elim (iha.1 h.1 q) (ihb.2 h.2 q)
  | head s a ih | fn s a ih =>
    refine ⟨fun h q hq => ?_, fun h => by simp [ArgumentsHaveValuesOffCuts] at h⟩
    unfold Expr.partsWithoutConstantBases at hq
    split at hq
    · rename_i hb
      obtain rfl := List.mem_singleton.1 hq
      exact definedWithPowers_of_hasValueOffCuts L (by exact hb) h
    · exact ih.2 (by simp only [HasValueOffCuts] at h; exact h.1) q hq
  | bind s x b a _ ih =>
    refine ⟨fun h q hq => ?_, fun h => by simp [ArgumentsHaveValuesOffCuts] at h⟩
    unfold Expr.partsWithoutConstantBases at hq
    split at hq
    · rename_i hb
      obtain rfl := List.mem_singleton.1 hq
      exact definedWithPowers_of_hasValueOffCuts L (e := .bind s x b a) hb h
    · exact ih.2 (by simp only [HasValueOffCuts] at h; exact h.1) q hq

end Parts

section

variable {E : HeadInterpretation ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

theorem hasValueOffCuts_undefinedOnBranchCutsOf {V : List String} {ρ : String → ℂ} {F : Expr} (hF : HasValueOffCuts J Q .complex V ρ F) :
    ∀ {es : List Expr}, (∀ e ∈ es, HasValueOffCuts J Q .complex V ρ e ∧ evalWithPowers J Q ρ e ∈ Complex.slitPlane) →
      HasValueOffCuts J Q .complex V ρ (undefinedOnBranchCutsOf F es)
  | [], _ => hF
  | e :: es, h => by
    obtain ⟨h1, h2⟩ := h e (List.mem_cons_self ..)
    have ih := hasValueOffCuts_undefinedOnBranchCutsOf hF fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [undefinedOnBranchCutsOf, HasValueOffCuts, true_and]
    refine ⟨ih, h1, by simp [evalWithPowers], .inr ?_⟩
    cases e.variesWith V
    · exact Complex.slitPlane_ne_zero h2
    · exact .inl h2

/-- **The cuts stay thin when constants have principal values.** -/
theorem cutsAreThin_of_parts {r : CalculusRule} {es : List Expr}
    (h : BranchCutsAreThin J Q r.x r.conditionsWithoutConstantBases r.partsWithoutConstantBases es) (env : String → ℂ)
    (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues J Q .complex env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complex r.varyingVariables (Function.update env r.x v) r.body) :
    ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, HasValueOffCuts J Q .complex r.varyingVariables (Function.update env r.x v)
      (undefinedOnBranchCutsOf r.body es) := by
  have L := PrincipalValueLaws.complexWithHeads E
  have hp := h env (fun c hm => by
    obtain ⟨hm, hb⟩ := List.mem_filter.1 hm
    exact conditionHoldsWithPowers_of_conditionHoldsWithPrincipalValues L hb (hc c hm)) t
    (hF.mono fun v hv => definedWithPowers_sumOf ((definedWithPowers_partsWithoutConstantBases L _).1 hv))
  refine (hp.and_eventually hF.eventually_nhds).mono fun s hs => ?_
  filter_upwards [hs.1, hs.2] with v h1 h2
  refine hasValueOffCuts_undefinedOnBranchCutsOf h2 fun e he => ?_
  have h3 := ((definedWithPowers_undefinedOnBranchCutsOf_complex _ es).1 h1).2 e he
  exact ⟨hasValueOffCuts_of_definedWithPowers L _ h3.1, h3.2⟩

end

end OSR.FractionalPower
