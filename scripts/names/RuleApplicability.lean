module

public import OSR.Calculus
public import Mathlib.Topology.Neighborhoods

@[expose] public section
noncomputable section

/-!
# That a rule applies at a point

A rule applies at a point when its conditions hold and its integrand is defined near the point.  Theorems that a
rule is not vacuous use these definitions.  The variable is `x`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus Filter Topology

/-- The conditions of the rule hold, and its integrand is defined near `t`. -/
def RuleAppliesAt {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K) (r : CalculusRule)
    (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions, c.Holds I env) ∧ ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body

/-- `RuleAppliesAt` over the real numbers. -/
def RealRuleAppliesAt (r : CalculusRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds .real env) ∧ ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r.body

/-- `RuleAppliesAt`, and the integrand is not zero at `t`. -/
def RuleAppliesAtWithNonzeroIntegrand {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K)
    (r : CalculusRule) (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions, c.Holds I env) ∧ (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body) ∧
    eval I (Function.update env "x" t) r.body ≠ 0

/-- For some values of the parameters, the rule applies at 1 with an integrand that is not zero there. -/
def RuleAppliesAtOneWithNonzeroIntegrand {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K)
    (r : CalculusRule) : Prop :=
  ∃ env : String → K, (∀ c ∈ r.conditions, c.Holds I env) ∧
    (∀ᶠ z in 𝓝 (1 : K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" (1 : K)) r.body ≠ 0

end OSR.Toolkit
