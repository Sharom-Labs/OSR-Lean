module

public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style

/-! # Two integrals with factors that are constant near each point

* `InterpretationLaws.reduction_holds_of_two_locally_constant_factors`: `∫ F = C₁ ∫ H₁ + C₂ ∫ H₂` if near each point `C₁` and `C₂` are numbers and
  `F = C₁ H₁ + C₂ H₂`. -/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The value of an expression in which no antiderivative occurs. -/
theorem InterpretationLaws.exprValue_assignmentWithIntegralValues_of_containsNoIntegral {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {C : Expr} {ns : List String} (hn : containsNoIntegral ns C = true) (env : String → 𝕜)
    (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    exprValue I P (assignmentWithIntegralValues env ns Φ "x" v) C = exprValue I P (Function.update env "x" v) C ∧
      (TermIsDefined I P (assignmentWithIntegralValues env ns Φ "x" v) C ↔ TermIsDefined I P (Function.update env "x" v) C) := by
  refine L.exprValue_congr_assignment C fun m hm => ?_
  have hm' := List.all_eq_true.1 hn m hm
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hm'
  by_cases hx : m = "x"
  · subst hx
    simp [assignmentWithIntegralValues]
  · simp only [assignmentWithIntegralValues, Function.update_of_ne hx, hm', ite_false]

/-- **Two factors that are constant near each point.**  Near each point `t` where the integrand is
defined, `C₁` is the number `K₁`, `C₂` is the number `K₂`, and `K₁ H₁ + K₂ H₂` is the integrand. -/
theorem InterpretationLaws.reduction_holds_of_two_locally_constant_factors {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition} {F C₁ H₁ C₂ H₂ : Expr} {n₁ n₂ : String}
    (hn : (n₁ ≠ "x" ∧ n₂ ≠ "x" ∧ n₁ ≠ n₂) ∧ containsNoIntegral [n₁, n₂] C₁ = true ∧ containsNoIntegral [n₁, n₂] C₂ = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      TermIsDefined I P (Function.update env "x" t) F → ∃ K₁ K₂ : 𝕜, ∀ᶠ x in 𝓝 t,
        TermIsDefined I P (Function.update env "x" x) F →
          (TermIsDefined I P (Function.update env "x" x) H₁ ∧ TermIsDefined I P (Function.update env "x" x) H₂) ∧
            (TermIsDefined I P (Function.update env "x" x) C₁ ∧ TermIsDefined I P (Function.update env "x" x) C₂) ∧
            (exprValue I P (Function.update env "x" x) C₁ = K₁ ∧ exprValue I P (Function.update env "x" x) C₂ = K₂) ∧
              K₁ * exprValue I P (Function.update env "x" x) H₁ + K₂ * exprValue I P (Function.update env "x" x) H₂ =
                exprValue I P (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .add (.app2 .mul C₁ (.var n₁)) (.app2 .mul C₂ (.var n₂)))
      [(n₁, H₁), (n₂, H₂)] := by
  obtain ⟨⟨hx₁, hx₂, h₁₂⟩, hC₁, hC₂⟩ := hn
  intro env hc t hF
  have hc' : ∀ cs : List Condition, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → AllConditionsHold I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hF' : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F :=
    hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  obtain ⟨K₁, K₂, hK⟩ := h env (hc' cs hc) t hF'.self_of_nhds
  have hA := hF'.and hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain rfl | rfl := hi
    · exact hA.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hv.2 hv.1).1.1
    · exact hA.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hv.2 hv.1).1.2
  have r₁ := fun v => L.exprValue_assignmentWithIntegralValues_of_containsNoIntegral hC₁ env Φ v
  have r₂ := fun v => L.exprValue_assignmentWithIntegralValues_of_containsNoIntegral hC₂ env Φ v
  have w₁ : ∀ v, assignmentWithIntegralValues env [n₁, n₂] Φ "x" v n₁ = Φ n₁ v := fun v => by
    simp [assignmentWithIntegralValues, Function.update_of_ne hx₁]
  have w₂ : ∀ v, assignmentWithIntegralValues env [n₁, n₂] Φ "x" v n₂ = Φ n₂ v := fun v => by
    simp [assignmentWithIntegralValues, Function.update_of_ne hx₂]
  refine ⟨hA.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    ⟨⟨(r₁ v).2.2 (hv.2 hv.1).2.1.1, trivial⟩, (r₂ v).2.2 (hv.2 hv.1).2.1.2, trivial⟩, ?_⟩
  have hd := ((hΦ (n₁, H₁) (by simp)).const_mul K₁).add ((hΦ (n₂, H₂) (by simp)).const_mul K₂)
  have hf : (fun v => evalWithPowers I P (assignmentWithIntegralValues env [n₁, n₂] Φ "x" v)
      (.app2 .add (.app2 .mul C₁ (.var n₁)) (.app2 .mul C₂ (.var n₂)))) =ᶠ[𝓝 t]
      (fun v => K₁ * Φ n₁ v) + fun v => K₂ * Φ n₂ v := hA.mono fun v hv => by
    show evalWithPowers I P (assignmentWithIntegralValues env [n₁, n₂] Φ "x" v)
      (.app2 .add (.app2 .mul C₁ (.var n₁)) (.app2 .mul C₂ (.var n₂))) = K₁ * Φ n₁ v + K₂ * Φ n₂ v
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, ← (hv.2 hv.1).2.2.1.1, ← (hv.2 hv.1).2.2.1.2, ← (r₁ v).1, ← (r₂ v).1, ← w₁, ← w₂]
    rfl
  refine (hd.congr_of_eventuallyEq hf).congr_deriv ?_
  have ht := hA.self_of_nhds
  simp only []
  rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  exact (ht.2 ht.1).2.2.2

end OSR.Toolkit
