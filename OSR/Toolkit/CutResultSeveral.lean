module

public import OSR.Toolkit.BranchCutLogarithm
import Mathlib.Data.String.Basic
import OSR.Toolkit.BranchCutDirect
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section

/-!
# Rules over ℂ with several integrals in the result, off branch cuts

The result is `A(x) + Σ kᵢ ∫ Hᵢ dx` with constants `kᵢ`.  `holdsForAllExponentsWithHeads_awayFromBranchCuts_several_integrals_near_point` reads the rule with logarithms that have a value
only off their cut, and `holdsForAllExponentsWithHeads_awayFromBranchCuts_several_integrals_at_point` reads it with the values of core v2, for results whose logarithms jump only inside
the integrals.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_integral_sum {Φ : String → 𝕜 → 𝕜} {k : String → 𝕜} {d : String × Expr → 𝕜} {t : 𝕜} :
    ∀ {Is : List (String × Expr)}, (∀ i ∈ Is, HasDerivAt (Φ i.1) (d i) t) →
      HasDerivAt (fun v => (Is.map fun i => k i.1 * Φ i.1 v).sum) (Is.map fun i => k i.1 * d i).sum t
  | [], _ => by simpa using hasDerivAt_const t (0 : 𝕜)
  | i :: Is, h => by
    simp only [List.map_cons, List.sum_cons]
    exact ((h i (by simp)).const_mul (k i.1)).fun_add (hasDerivAt_integral_sum fun j hj => h j (by simp [hj]))

/-- `G = A + Σ kᵢ Iᵢ` and `F = A' + Σ kᵢ Hᵢ` at one point, and all of them have a value there. -/
def SeveralIntegralsReductionAt (I : FieldInterpretation 𝕜) (P : PowerExtension I) (x : String) (Is : List (String × Expr)) (F G : Expr) (env : String → 𝕜) (t : 𝕜) : Prop :=
  ∃ (A : 𝕜 → 𝕜) (k : String → 𝕜) (A' : 𝕜),
    (∀ (v : 𝕜) (z : String → 𝕜), exprValue I P (Function.update (fun n => if n ∈ Is.map (·.1) then z n else env n) x v) G =
      A v + (Is.map fun i => k i.1 * z i.1).sum) ∧
    HasDerivAt A A' t ∧ (∀ i ∈ Is, TermIsDefined I P (Function.update env x t) i.2) ∧
    (∀ z : String → 𝕜, TermIsDefined I P (Function.update (fun n => if n ∈ Is.map (·.1) then z n else env n) x t) G) ∧
    A' + (Is.map fun i => k i.1 * exprValue I P (Function.update env x t) i.2).sum = exprValue I P (Function.update env x t) F

theorem InterpretationLaws.recurrence_several_at {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {x : String} {Is : List (String × Expr)}
    {F G : Expr} {env : String → 𝕜} {t : 𝕜} (h : ∀ᶠ t in 𝓝 t, SeveralIntegralsReductionAt I P x Is F G env t) :
    (∀ i ∈ Is, ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ Is, HasDerivAt (Φ i.1) (evalWithPowers I P (Function.update env x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (assignmentWithIntegralValues env (Is.map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => evalWithPowers I P (assignmentWithIntegralValues env (Is.map (·.1)) Φ x v) G) (evalWithPowers I P (Function.update env x t) F) t := by
  refine ⟨fun i hi => h.mono fun v ⟨_, _, _, _, _, h1, _⟩ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (h1 i hi), fun Φ hΦ => ⟨h.mono fun v hv => ?_, ?_⟩⟩
  · obtain ⟨_, _, _, _, _, _, hG, _⟩ := hv
    exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hG fun n => Φ n v)
  · obtain ⟨A, k, A', e, hA, -, -, hv⟩ := h.self_of_nhds
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, ← hv]
    refine (hA.fun_add (hasDerivAt_integral_sum (k := k) hΦ)).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
    · simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    · exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.trans (e v fun n => Φ n v)

end

variable {hs : List HeadSemantics} {r : CalculusRule}

/-- A rule with several integrals in its result, off the cuts of the functions in the integrand and in the result. -/
theorem holdsForAllExponentsWithHeads_awayFromBranchCuts_several_integrals_near_point (hr : (decide (r.shape = .antiderivRec) && satisfiesOffCutRequirements r) = true)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      AllConditionsHold (complexAwayFromLogCut E) (powerAwayFromLogCut E) env r.conditions → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, TermIsDefined (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) r.body ∧
        ∀ e ∈ r.offCutComplex, exprValue (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) e ∈ Complex.slitPlane) →
      SeveralIntegralsReductionAt (complexAwayFromLogCut E) (powerAwayFromLogCut E) r.x r.integrals r.body r.result env t) :
    r.HoldsForAllExponentsWithHeads hs .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts_result_recurrence hr hsup hthin fun E hE env hc t hF hcut => by
    have L := InterpretationLaws.complex_away_from_log_cut E
    refine L.recurrence_several_at ?_
    filter_upwards [hF.eventually_nhds, hcut.eventually_nhds] with s h1 h2
    refine h E hE env (L.allConditionsHold_of_conditions hc) s ?_
    filter_upwards [h1, h2] with v h3 h4
    exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h3, fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ h4 e he⟩

/-- The same with the values of core v2: the cuts are used only where the proof needs them. -/
theorem holdsForAllExponentsWithHeads_awayFromBranchCuts_several_integrals_at_point (hr : r.shape = .antiderivRec ∧ r.excluded = [] ∧ r.offCutComplex ≠ [])
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.conditions → ∀ t : ℂ,
      TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t) r.body →
      (∀ e ∈ r.offCutComplex, exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t) e ∈
        Complex.slitPlane) →
      SeveralIntegralsReductionAt (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) r.x r.integrals r.body r.result env t) :
    r.HoldsForAllExponentsWithHeads hs .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts_recurrence hr hsup hthin fun E hE env hc t hF => by
    have L := InterpretationLaws.complexWithHeads E
    refine L.recurrence_several_at (hF.mono fun s hs => ?_)
    exact h E hE env (L.allConditionsHold_of_conditions hc) s ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hs.1) fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (hs.2 e he).2

/-- A rule that rewrites the integrand, where the two integrands are equal off the cuts. -/
theorem holdsForAllExponentsWithHeads_awayFromBranchCuts_rewriting {n : String} {H : Expr} (hr : r.shape = .antiderivRec ∧ r.excluded = [] ∧ r.offCutComplex ≠ [])
    (hi : r.integrals = [(n, H)] ∧ r.result = .var n ∧ n ≠ r.x) (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.body →
      (∀ e ∈ r.offCutComplex, exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e ∈ Complex.slitPlane) →
      TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env H ∧
        exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env H = exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.body) :
    r.HoldsForAllExponentsWithHeads hs .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts_several_integrals_at_point hr hsup hthin fun E hE env _ t hF hcut => by
    obtain ⟨h1, h2⟩ := h E hE _ hF hcut
    rw [hi.1, hi.2.1]
    refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => ?_, hasDerivAt_const _ _, fun i hi => ?_, fun z => trivial, ?_⟩
    · simp [exprValue, Function.update_of_ne hi.2.2]
    · obtain rfl := List.mem_singleton.1 hi
      exact h1
    · simpa using h2

end OSR.Toolkit
