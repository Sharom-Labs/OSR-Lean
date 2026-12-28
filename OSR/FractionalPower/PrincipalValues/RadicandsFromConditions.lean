module

public import OSR.FractionalPower.PrincipalValues.TurnedBranchTransfer
import OSR.FractionalPower.PrincipalValues.ThinCuts
import OSR.Toolkit.BranchCuts

@[expose] public section

/-!
# Radicands that the conditions keep off the cut

The turned branch gives a rule with principal values if the integrand keeps every varying radicand of the result off its
cut (`Expr.isCoveredBy`).  Here the conditions may help: `(c + d x) ^ n` keeps `c + d x` off the cut if `n` is no integer.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The integrand may be replaced by one with the same values that has a value wherever the conditions hold and the integrand has one. -/
theorem holdsOnDomain_antiderivRec_of_integrand {r : CalculusRule} {D : (String → 𝕜) → Expr → Prop} {C : (String → 𝕜) → Condition → Prop}
    {F F' : Expr} (hs : r.shape = .antiderivRec) (hv : ∀ ρ : String → 𝕜, evalWithPowers I P ρ F' = evalWithPowers I P ρ F)
    (hD : ∀ env, (∀ c ∈ r.conditions, C env c) → ∀ v, D (Function.update env r.x v) F → D (Function.update env r.x v) F')
    (h : r.HoldsOnDomain I P D C F') : r.HoldsOnDomain I P D C F := by
  unfold CalculusRule.HoldsOnDomain at h ⊢
  simp only [hs, hv] at h ⊢
  exact fun env hc t ht => h env hc t (ht.mono fun v => hD env hc v)

end

/-- **A rule with principal values from its proof for every branch, if the conditions keep the radicands `es` off the cut.** -/
theorem holdsForAllExponentsWithHeads_of_turned_of_radicands {hs : List HeadSemantics} {r : CalculusRule} (es : List Expr)
    (hr : r.canBeTurned (undefinedOnBranchCutsOf r.body es) = true) (hshape : r.shape = .antiderivRec) (hcut : r.offCutComplex = [])
    (hex : r.excluded = []) (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hes : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) → ∀ v,
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex r.varyingVariables
        (Function.update env r.x v) r.body → ∀ e ∈ es,
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex r.varyingVariables
        (Function.update env r.x v) e ∧
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x v) e ∈
        Complex.slitPlane)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ReductionHoldsForAllExponents _ (PowerExtension.turned E δ) r.x r.conditions r.body r.result r.integrals)
    (hn : (r.hasNoConstantArguments && es.all (Expr.hasNoConstantArguments r.varyingVariables)) = true := by decide) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  obtain ⟨hn, hne⟩ := Bool.and_eq_true_iff.1 hn
  obtain ⟨⟨nC, nF⟩, -⟩ := CalculusRule.hasNoConstantArguments_iff.1 hn
  refine ⟨hsup, fun E hE => ⟨fun hne => absurd hcut hne, fun _ _ _ _ e he => (by simp [hex] at he), ?_⟩⟩
  rw [hcut, hex]
  refine holdsOnDomain_antiderivRec_of_integrand hshape (fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _)
    (fun env hc v hv => hasValueOffCuts_undefinedOnBranchCutsOf hv (hes E hE env hc v hv))
    (holdsOnDomain_of_complexRoots nC (hasNoConstantArguments_undefinedOnBranchCutsOf nF hne)
      (holdsOnDomain_of_turned hr (fun _ _ => integersFollow_nil) fun δ h0 h1 => ?_))
  unfold CalculusRule.HoldsForIntegrandWithPowers
  simp only [hshape]
  intro env hc t ht
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  have body : ∀ {ρ : String → ℂ} {l : List Expr}, DefinedWithPowers _ (PowerExtension.turned E δ) ρ (undefinedOnBranchCutsOf r.body l) →
      DefinedWithPowers _ (PowerExtension.turned E δ) ρ r.body := fun {ρ l} => by
    induction l with
    | nil => exact id
    | cons e l ih => exact fun h => ih h.1
  exact h E hE δ h0 h1 env hc t (ht.mono fun _ => body)

end OSR.FractionalPower
