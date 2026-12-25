module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.BranchCutDirect
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section

/-! # Results that are a sum of integrals with locally constant factors

`∫ F dx = φ₁(x) ∫ H₁ dx + … + φₖ(x) ∫ Hₖ dx` with `φᵢ' = 0`, over ℂ off the branch cuts. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem hasDerivAt_sum_locally_constant {𝕜 : Type} [NontriviallyNormedField 𝕜] {φ Φ : String → 𝕜 → 𝕜} {w : Expr → 𝕜} {t : 𝕜} :
    ∀ l : List (String × Expr), (∀ i ∈ l, HasDerivAt (φ i.1) 0 t ∧ HasDerivAt (Φ i.1) (w i.2) t) →
      HasDerivAt (fun v => (l.map fun i => φ i.1 v * Φ i.1 v).sum) (l.map fun i => φ i.1 t * w i.2).sum t
  | [], _ => by simpa using hasDerivAt_const t (0 : 𝕜)
  | i :: l, h => by
    have h1 := hasDerivAt_sum_locally_constant l fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨h2, h3⟩ := h i List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    exact ((h2.fun_mul h3).congr_deriv (by ring)).fun_add h1

/-- A rule whose result is a sum of its integrals with locally constant factors, off its branch cuts. -/
theorem holdsForAllExponentsWithHeads_sum_of_integrals_off_branch_cuts {hs : List HeadSemantics} {r : CalculusRule}
    (hr : r.shape = .antiderivRec ∧ r.excluded = [] ∧ r.offCutComplex ≠ []) (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.conditions → ∀ t : ℂ,
      TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t) r.body →
      (∀ e ∈ r.offCutComplex,
        exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t) e ∈ Complex.slitPlane) →
      ∃ φ : String → ℂ → ℂ,
        (∀ (Φ : String → ℂ → ℂ) v, exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result = (r.integrals.map fun i => φ i.1 v * Φ i.1 v).sum) ∧
        (∀ i ∈ r.integrals, HasDerivAt (φ i.1) 0 t ∧
          TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t) i.2) ∧
        (∀ Φ : String → ℂ → ℂ, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x t) r.result) ∧
        (r.integrals.map fun i => φ i.1 t *
          exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t) i.2).sum =
            exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t) r.body) :
    r.HoldsForAllExponentsWithHeads hs .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts_recurrence hr hsup hthin fun E hE env hc t hF => by
    have L := InterpretationLaws.complexWithHeads E
    have h1 := hF.mono fun v hv => h E hE env (L.allConditionsHold_of_conditions hc) v ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv.1) fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ e).1 ▸ (hv.2 e he).2
    refine ⟨fun i hi => h1.mono fun v ⟨_, _, h2, _⟩ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (h2 i hi).2, fun Φ hΦ =>
      ⟨h1.mono fun v ⟨_, _, _, h2, _⟩ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (h2 Φ), ?_⟩⟩
    obtain ⟨φ, e, h2, -, h3⟩ := h1.self_of_nhds
    simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, e]
    rw [← h3]
    exact hasDerivAt_sum_locally_constant (w := fun H => exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env r.x t) H) _ fun i hi => ⟨(h2 i hi).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ hΦ i hi⟩

end OSR.Toolkit
