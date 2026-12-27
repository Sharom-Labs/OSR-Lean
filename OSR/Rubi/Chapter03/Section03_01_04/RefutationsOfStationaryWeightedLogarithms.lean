module

public import OSR.Rubi.Chapter03.Section03_01_04.ProofsBalancedWeightedLogarithmPower
public import OSR.Rubi.Chapter03.Section03_01_04.ProofsWeightedLogarithmWithBinomialPrimitiveDivisor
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
theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor_not_holds_complex :
    ¬ rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor.heads by simp [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 0 1 1) 1
    (z := monomialLogArgument) (by simp [monomialLogArgument, monomialLogArgument, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, monomialLogChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, monomialLogChart] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, monomialLogChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 0 1 1) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor_not_holds_complex :
    ¬ rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor.heads by simp [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 0 1 1) 1
    (z := monomialLogArgument) (by simp [monomialLogArgument, monomialLogArgument, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, monomialLogChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, monomialLogChart] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, monomialLogChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 0 1 1) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor_not_holds_complex :
    ¬ rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor.heads by simp [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 0 1 1) 1
    (z := monomialLogArgument) (by simp [monomialLogArgument, monomialLogArgument, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, monomialLogChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, monomialLogChart] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, monomialLogChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 0 1 1) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor_not_holds_complex :
    ¬ rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.heads by simp [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 0 1 1) 1
    (z := monomialLogArgument) (by simp [monomialLogArgument, monomialLogArgument, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, monomialLogChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, monomialLogChart] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, monomialLogChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 0 1 1) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_not_holds_complex :
    ¬ rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads by simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample (-3) 1 1) 1
    (z := monomialLogArgument) (by simp [binomialWeightLogArgument, monomialLogArgument, rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, binomialWeightLogChart, affineWeightLogDenominator]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, binomialWeightLogChart, affineWeightLogDenominator] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, binomialWeightLogChart, affineWeightLogDenominator]
  · exact monomialLogArgument_not_slit_at_zero_order (sample (-3) 1 1) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_not_holds_complex :
    ¬ rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads by simp [rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := monomialLogArgument) (by simp [binomialWeightLogArgument, monomialLogArgument, rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, binomialWeightLogChart, affineWeightLogDenominator]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, binomialWeightLogChart, affineWeightLogDenominator] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, binomialWeightLogChart, affineWeightLogDenominator]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 1) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders_not_holds_complex :
    ¬ rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders.heads by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := monomialLogArgument) (by simp [binomialWeightLogArgument, monomialLogArgument, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 1) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders_not_holds_complex :
    ¬ rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := monomialLogArgument) (by simp [binomialWeightLogArgument, monomialLogArgument, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 1) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders_not_holds_complex :
    ¬ rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders.heads by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := monomialLogArgument) (by simp [binomialWeightLogArgument, monomialLogArgument, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 1) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_not_holds_complex :
    ¬ rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := monomialLogArgument) (by simp [binomialWeightLogArgument, monomialLogArgument, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 1) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders_not_holds_complex :
    ¬ rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 0) 1
    (z := monomialLogArgument) (by simp [binomialWeightLogArgument, monomialLogArgument, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 0) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_not_holds_complex :
    ¬ rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 0) 1
    (z := monomialLogArgument) (by simp [binomialWeightLogArgument, monomialLogArgument, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 0) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

end OSR.Rubi
