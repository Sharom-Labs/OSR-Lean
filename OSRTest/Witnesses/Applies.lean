module

public import OSR.Core.Calculus
public import OSR.Rule
public import OSR.Toolkit.RuleApplicability

@[expose] public section
noncomputable section

/-! What it means that a rule applies at a sample point: its conditions hold, and its integrand is defined near the point (in some forms, also nonzero). One definition for each family of checks. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology


end

section
open OSR OSR.Calculus Filter Topology


def RuleAppliesAtInItsVariable {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K) (R : CalculusRule) (env : String → K) (t : K) : Prop :=
  (∀ g ∈ R.conditions, g.Holds I env) ∧ ∀ᶠ v in 𝓝 t, Defined I (Function.update env R.x v) R.body


end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic


end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic


end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic


end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic


end

section
open OSR OSR.Calculus Filter Topology

def RuleAppliesSomewhere {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K) (R : CalculusRule) : Prop :=
  ∃ env : String → K, (∀ g ∈ R.conditions, g.Holds I env) ∧
    ∃ t : K, ∀ᶠ w in 𝓝 t, Defined I (Function.update env "x" w) R.body


end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]








end

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus Filter Topology


end

end OSR.Toolkit
