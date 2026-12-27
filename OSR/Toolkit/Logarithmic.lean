module

public import OSR.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.SymbolicDerivative.IntegralValues

@[expose] public section
noncomputable section

/-! # Splitting logarithms, and constant factors of their arguments -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

/-- The trailing factor is unchanged, so only the two weights need comparing. -/
theorem rewriting_holds_with_common_factor (F H K T : Expr) (cs : List Condition)
    (hk : "x" ∉ K.varList ∧ ∀ h ∈ ["I1"], h ∉ K.varList)
    (hweight : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t,
      Defined I (Function.update env "x" t) F →
      Defined I env K ∧ Defined I (Function.update env "x" t) H ∧
        eval I (Function.update env "x" t) F = eval I env K * eval I (Function.update env "x" t) H) :
    ReductionHolds I "x" cs (.app2 .mul F T) (.app2 .mul K (.var "I1")) [("I1", .app2 .mul H T)] := by
  intro env hcs t hF
  obtain ⟨hK, _, he⟩ := hweight env hcs t (show Defined I _ F ∧ Defined I _ T from hF.self_of_nhds).1
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    filter_upwards [hF] with v hv
    rw [Defined] at hv
    exact ⟨(hweight env hcs v hv.1).2.1, hv.2⟩
  · have h := hΦ ("I1", .app2 .mul H T) (by simp)
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, Defined, (eval_assignmentWithIntegralValues_const hk.1 hk.2 env Φ v).2, hK, true_and]
    · have hf : (fun v => eval I (assignmentWithIntegralValues env ["I1"] Φ "x" v) (.app2 .mul K (.var "I1"))) =
          fun v => eval I env K * Φ "I1" v := by
        funext v
        simp only [eval, (eval_assignmentWithIntegralValues_const hk.1 hk.2 env Φ v).1]
        simp [assignmentWithIntegralValues]
      simp only [List.map_cons, List.map_nil, hf]
      rw [eval, he, mul_assoc]
      exact h.const_mul _

end

section
open OSR OSR.Calculus Filter Topology




abbrev conditionVariableIsZero (s : String) : Condition := .eq (variableExpression s) (.int 0)

abbrev conditionIsZero (e : Expr) : Condition := .eq e (.int 0)

/-- Compile a disjunction of two sets of required conditions into ordinary OSR conditions. -/
def disjunctionsOfConditions (p q : List Condition) : List Condition := p.flatMap fun a => q.map (.or a)

def AllConditionsHoldComplex (env : String → ℂ) (cs : List Condition) : Prop := ∀ c ∈ cs, c.Holds FieldInterpretation.complex env

theorem allConditionsHoldComplex_disjunctionsOfConditions_iff {p q : List Condition} {env : String → ℂ} : AllConditionsHoldComplex env (disjunctionsOfConditions p q) ↔ AllConditionsHoldComplex env p ∨ AllConditionsHoldComplex env q := by
  constructor
  · intro h
    by_cases hp : AllConditionsHoldComplex env p
    · exact Or.inl hp
    · right
      simp only [AllConditionsHoldComplex,not_forall] at hp
      obtain ⟨a,ha,na⟩ := hp
      intro b hb
      exact (h (.or a b) (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)).resolve_left na
  · intro ok c hc
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    rcases ok with hp|hq
    · exact Or.inl (hp a ha)
    · exact Or.inr (hq b hb)

abbrev conditionLogarithmFactorIsZero (u : Expr) (p : String) : Condition :=
  conditionIsZero (sumExpression (variableExpression "a") (productExpression (variableExpression "b") (.app1 .ln (productExpression (variableExpression "c") (.pow u (variableExpression p))))))

def ruleWithExtraConditions (r : CalculusRule) (suffix : String) (cs : List Condition) : CalculusRule :=
  {r with id := r.id ++ suffix, conditions := r.conditions ++ cs}

theorem extra_conditions_hold_of_restricted_rule {r : CalculusRule} {suffix : String} {cs : List Condition} {env : String → ℂ}
    (guards : AllConditionsHoldComplex env (ruleWithExtraConditions r suffix cs).conditions) : AllConditionsHoldComplex env cs :=
  fun c hc => guards c (List.mem_append_right _ hc)

end

end OSR.Toolkit
