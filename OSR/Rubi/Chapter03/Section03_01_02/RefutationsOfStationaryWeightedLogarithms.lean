module

public import OSR.Rubi.Chapter03.Section03_01_02.ProofsWeightedLinearLogarithmsWithLogarithmChart
import OSR.Rubi.Chapter03.StationaryLogarithmCuts

@[expose] public section

/-! # Stationary logarithms in weighted rules

A negative constant logarithm still has a value, but an explicit cut for its
stationary argument would remove the entire neighborhood of a defined source.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sample (m a e : ℂ) (s : String) : ℂ :=
  if s = "c" then -1 else if s = "n" ∨ s = "b" then 0
  else if s = "m" then m else if s = "a" then a else if s = "e" then e else 1

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart_not_holds_complex :
    ¬ rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads by simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 0 0) 1
    (z := monomialLogArgument) (by simp [weightedLogArgument, monomialLogArgument, rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart, rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, weightedLogChart, weightedLogDivisor, weightedLogBalance]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart, rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, weightedLogChart, weightedLogDivisor, weightedLogBalance] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart, rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, weightedLogChart, weightedLogDivisor, weightedLogBalance]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 0 0) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart_not_holds_complex :
    ¬ rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads by simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 0) 1
    (z := monomialLogArgument) (by simp [weightedLogArgument, monomialLogArgument, rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart, rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, weightedLogChart, weightedLogDivisor, weightedLogBalance]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart, rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, weightedLogChart, weightedLogDivisor, weightedLogBalance] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart, rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, weightedLogChart, weightedLogDivisor, weightedLogBalance]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 0) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests_not_holds_complex :
    ¬ rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.HoldsForAllExponentsWithHeads rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.heads by simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 0) 1
    (z := monomialLogArgument) (by simp [weightedLogArgument, monomialLogArgument, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReduction, weightedLogChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReduction, weightedLogChart] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReduction, weightedLogChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 0) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_not_holds_complex :
    ¬ rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.HoldsForAllExponentsWithHeads rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads by simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 0) 1
    (z := monomialLogArgument) (by simp [weightedLogArgument, monomialLogArgument, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReduction, weightedLogChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReduction, weightedLogChart] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReduction, weightedLogChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 0) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

end OSR.Rubi
