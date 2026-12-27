module

public import OSR.Calculus
import OSR.LinearCombinationOfIntegrals

@[expose] public section
noncomputable section

/-! # Rewriting by a recurrence with weights. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- The source wildcard u may be instantiated by a function of the integration
variable. At each point its value is arbitrary. -/
def assignmentWithUAndX (env : String → K) (z w : K) :=
  Function.update (Function.update env "u" w) "x" z

def WeightedRecurrenceStep (I : FieldInterpretation K) (cs : List Condition) (F H C : Expr) : Prop :=
  ∀ env : String → K, (∀ c ∈ cs, c.Holds I env) → ∀ z w : K,
    Defined I (assignmentWithUAndX env z w) F →
      Defined I env C ∧ Defined I (assignmentWithUAndX env z w) H ∧
        eval I (assignmentWithUAndX env z w) F = eval I env C * eval I (assignmentWithUAndX env z w) H

/-- Full recurrence for a varying weight, on the domain of the original
integrand. The residual primitive Φ alone must have the prescribed derivative. -/
theorem weighted_recurrence_hasDerivAt {I : FieldInterpretation K} {cs : List Condition} {F H C : Expr}
    (step : WeightedRecurrenceStep I cs F H C) (env : String → K) (guards : ∀ c ∈ cs, c.Holds I env)
    (u : K → K) (t : K) (src : ∀ᶠ z in 𝓝 t, Defined I (assignmentWithUAndX env z (u z)) F) :
    Defined I env C ∧ (∀ᶠ z in 𝓝 t, Defined I (assignmentWithUAndX env z (u z)) H) ∧
      ∀ Φ : K → K, HasDerivAt Φ (eval I (assignmentWithUAndX env t (u t)) H) t →
        HasDerivAt (fun z => eval I env C * Φ z) (eval I (assignmentWithUAndX env t (u t)) F) t := by
  have point := step env guards t (u t) src.self_of_nhds
  refine ⟨point.1, ?_, ?_⟩
  · filter_upwards [src] with z hz using (step env guards z (u z) hz).2.1
  · intro Φ deriv
    rw [point.2.2]
    exact deriv.const_mul _

theorem weightedRecurrenceStep_at_fixed_parameter {I : FieldInterpretation K} {cs : List Condition} {F H C : Expr}
    (step : WeightedRecurrenceStep I cs F H C) (env : String → K) (guards : ∀ c ∈ cs, c.Holds I env)
    (t : K) (src : ∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) F) :
    Defined I env C ∧ (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) H) ∧
      eval I (Function.update env "x" t) F = eval I env C * eval I (Function.update env "x" t) H := by
  have step' (z : K) := step env guards z (env "u")
  simp only [assignmentWithUAndX, Function.update_eq_self] at step'
  have point := step' t src.self_of_nhds
  exact ⟨point.1, src.mono (fun z h => (step' z h).2.1), point.2.2⟩

theorem rewriting_holds_of_weighted_recurrence {I : FieldInterpretation K} {cs : List Condition} {F H : Expr}
    (step : WeightedRecurrenceStep I cs F H (.int 1)) :
    ReductionHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env guards t src
  obtain ⟨_, dom, eq⟩ := weightedRecurrenceStep_at_fixed_parameter step env guards t src
  refine ⟨?_, fun Φ slopes => ?_⟩
  · simpa using dom
  · have h := slopes ("I1", H) (by simp)
    simpa [Defined,eval,assignmentWithIntegralValues,eq] using h

theorem scaled_rewriting_holds_of_weighted_recurrence {I : FieldInterpretation K} {cs : List Condition} {F H C : Expr}
    (free : "x" ∉ C.varList ∧ ∀ h ∈ ["I1"], h ∉ C.varList)
    (step : WeightedRecurrenceStep I cs F H C) :
    ReductionHolds I "x" cs F (.app2 .mul C (.var "I1")) [("I1", H)] :=
  SymbolicDerivative.scaled_rewriting_holds_with_definedness F H C free (weightedRecurrenceStep_at_fixed_parameter step)

end

end OSR.Toolkit
