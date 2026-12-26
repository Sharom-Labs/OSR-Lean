module

public import OSR.Toolkit.LocallyConstantExcluded

@[expose] public section

/-! # Reductions with a finite zero exclusion and no cut -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

/-- Build a reduction over ℂ with the simple zeros of its new denominator
still excluded, but without a slit-plane restriction. -/
theorem holdsForAllExponentsWithHeads_reduction_off_simple_zeros {hs : List HeadSemantics}
    {r : CalculusRule} {p : Expr} {ps : List Expr}
    (hr : r.shape = .antiderivRec ∧ r.x = "x" ∧ r.offCutComplex = [] ∧ r.excluded = p :: ps)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hex : ∀ E : HeadInterpretation ℂ, SimpleZeros (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.conditions r.body (p :: ps))
    (h : ∀ E : HeadInterpretation ℂ, ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions (undefinedAtZerosOf r.body (p :: ps)) r.result r.integrals) :
    CalculusRule.HoldsForAllExponentsWithHeads hs r .complex := by
  obtain ⟨hshape, hx, hcut, hz⟩ := hr
  refine ⟨hsup, fun E _ => ?_⟩
  simp only [hcut, CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    hshape, hx, hz, CalculusRule.HoldsForIntegrandWithPowers]
  exact ⟨(hex E).excluded_point_isolated (InterpretationLaws.complexWithHeads E), h E⟩

end OSR.Toolkit
