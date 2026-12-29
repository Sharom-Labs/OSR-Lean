module

public import OSR.FractionalPower.PrincipalValues.Statement

@[expose] public section

/-!
# Replacing redundant guards on principal-value antiderivatives

An off-cut proof can require a scalar to avoid the cut in order to start the
analytic argument. After transport to principal values, the same syntactic
`defined` test is interpreted by `ConditionHoldsWithPrincipalValues`. For
example a nonzero constant cube-root base may now lie on the negative real
axis. If its nonvanishing follows from other tests, the definedness test
can be removed altogether.

The replacement changes neither the domain used for the varying integrand
nor the lists of expression cuts and isolated exceptions. Implication of
conditions is used in each of the three parts of the principal statement.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- Transport a principal antiderivative along an implication between guard lists. -/
theorem antiderivative_on_principal_constant_chart {r : CalculusRule}
    (hs : r.shape = .antideriv) (cs : List Condition)
    (h : r.HoldsForAllExponentsWithHeads [] .complex)
    (imp : ∀ (E : HeadInterpretation ℂ) env,
      (∀ c ∈ cs, ConditionHoldsWithPrincipalValues
      (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) →
      ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) :
    ({ r with conditions := cs } : CalculusRule).HoldsForAllExponentsWithHeads [] .complex := by
  refine ⟨h.1, fun E hE => ?_⟩
  have H := h.2 E hE
  rcases r with ⟨_, _, shape, _⟩
  change shape = .antideriv at hs
  subst shape
  simp only [CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain] at H ⊢
  exact ⟨fun hne env hc => H.1 hne env (imp E env hc),
    fun env hc => H.2.1 env (imp E env hc), fun env hc => H.2.2 env (imp E env hc)⟩

end OSR.Toolkit
