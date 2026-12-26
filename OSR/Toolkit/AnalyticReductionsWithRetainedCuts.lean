module

public import OSR.Toolkit.AnalyticPowerExpressions
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section

/-! # Extending analytic reductions from their off-cut forms -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Once the new coefficient and residual are defined, analyticity on the
larger domain extends the old reduction across the discarded cuts. -/
theorem reduction_holds_retaining_cuts_of_defined
    {E : HeadInterpretation ℂ} {cs ds : List Condition} {F C H : Expr} {n : String} {es ks : List Expr}
    (hn : n ≠ "x" ∧ containsNoIntegral [n] C = true) (hk : ks ⊆ es)
    (hF : AnalyticPowerExpression "x" F) (hC : AnalyticPowerExpression "x" C) (hH : AnalyticPowerExpression "x" H) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ env : String → ℂ, AllConditionsHold I P env ds → ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
    BranchCutsAreThin I P "x" cs F es →
    ReductionHoldsForAllExponents I P "x" cs (undefinedOnBranchCutsOf F es) (.app2 .mul C (.var n)) [(n,H)] →
    (∀ env : String → ℂ, AllConditionsHold I P env ds → ∀ t : ℂ,
      DefinedWithPowers I P (Function.update env "x" t) (undefinedOnBranchCutsOf F ks) →
      DefinedWithPowers I P (Function.update env "x" t) C ∧ DefinedWithPowers I P (Function.update env "x" t) H) →
    BranchCutsAreThin I P "x" ds F ks ∧
    ReductionHoldsForAllExponents I P "x" ds (undefinedOnBranchCutsOf F ks) (.app2 .mul C (.var n)) [(n,H)] := by
  dsimp only
  intro hcs ht hold hdom
  let L := InterpretationLaws.complexWithHeads E
  refine reduction_holds_retaining_complex_cuts_of_factor L hn hk hcs ht hold fun env hc t hnear => ?_
  have hf := ((definedWithPowers_undefinedOnBranchCutsOf_complex F ks).1 hnear.self_of_nhds).1
  obtain ⟨hc', hh⟩ := hdom env hc t hnear.self_of_nhds
  refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hc',
    (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hh, ?_, ?_, ?_⟩
  · simpa only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using (hC.local_complex env t hc').1
  · simpa only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using (hH.local_complex env t hh).1.continuousAt
  · simpa only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using (hF.local_complex env t hf).1.continuousAt

/-- The flattened power may be used if its order is integral, or if the
original order already keeps the base off the cut. -/
theorem complex_power_defined_of_nonintegral_or_integral {E : HeadInterpretation ℂ} {b q s : ℂ}
    (h : (PowerExtension.complexWithHeads E).powDefined b q)
    (hq : (¬ ∃ j : ℤ, q = j) ∨ ∃ j : ℤ, s = j) :
    (PowerExtension.complexWithHeads E).powDefined b s := by
  rcases hq with hq | ⟨j, rfl⟩
  · rcases h with hb | ⟨_, hb⟩
    · exact .inl hb
    · exact False.elim (hq hb)
  · exact (InterpretationLaws.complexWithHeads E).pow.int_defined _ _
      ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ h)

end OSR.Toolkit
