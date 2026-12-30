module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Setting `d=0` leaves `e x` in the source but invalidates the printed logarithm's argument. -/
def inverseSecantZeroIntercept (s : String) : ℂ := if s = "d" then 0 else 1

/-- One witness with an undefined written result refutes the original reduction. -/
theorem not_holds_complex_reduction_with_undefined_result {r : CalculusRule} {hs : List HeadSemantics}
    (hshape : r.shape = .antiderivRec) (hcut : r.offCutComplex = []) (hex : r.excluded = [])
    (hcs : r.conditions = []) (hm : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hlookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2) (env : String → ℂ) (t : ℂ)
    (hF : ∀ (E : HeadInterpretation ℂ), ∀ᶠ v in 𝓝 t,
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex r.varyingVariables (Function.update env r.x v) r.body)
    (hG : ∀ (E : HeadInterpretation ℂ) Φ,
      ¬ HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex r.varyingVariables (assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x t) r.result) :
    ¬ r.HoldsForAllExponentsWithHeads hs .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hm
  have hp := (h.2 E hE).2.2
  simp only [hcut, hex, undefinedOnBranchCutsOf, undefinedAtZerosOf] at hp
  exact not_holdsOnDomain_of_reduction_result_undefined hshape hlookup env t
    (by simp [hcs]) (hF E) (hG E) hp

/-- Removing an implied parameter test from a reduction preserves the same cut chart. -/
theorem holds_complex_reduction_of_implied_conditions {r : CalculusRule} {hs : List HeadSemantics}
    {cs : List Condition} (hshape : r.shape = .antiderivRec)
    (hi : ∀ (E : HeadInterpretation ℂ) (env : String → ℂ),
      (∀ c ∈ cs, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) →
      ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c)
    (h : r.HoldsForAllExponentsWithHeads hs .complex) :
    ({r with conditions := cs}).HoldsForAllExponentsWithHeads hs .complex := by
  refine ⟨h.1, fun E hE => ?_⟩
  have p := h.2 E hE
  simp only [CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain, hshape,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at p ⊢
  exact ⟨fun he env hc => p.1 he env (hi E env hc), fun env hc => p.2.1 env (hi E env hc),
    fun env hc => p.2.2 env (hi E env hc)⟩

/-- The discriminant root in the printed logarithms is a constant principal root. -/
def inverseSecantDiscriminantRoot : Condition :=
  .defined (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
    (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))

theorem inverseSecantDiscriminantRoot_holds (E : HeadInterpretation ℂ) (env : String → ℂ) :
    ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex env inverseSecantDiscriminantRoot := by
  have h (z : ℂ) : ∃ n : ℤ, (2 : ℂ) = ↑n ∧ (n < 0 → z ≠ 0) := ⟨2, by norm_num⟩
  simp [h, inverseSecantDiscriminantRoot, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
    Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, intValue?_eq_some_iff,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]

end OSR.Toolkit
