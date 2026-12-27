module

public import OSR.Rubi.Chapter03.Section03_01_03.ProofsPowerOfLogOverLinearWithAffineLogarithm
public import OSR.Rubi.Chapter03.Section03_01_03.ProofsQuadraticWeightedLogOrders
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
theorem rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm_not_holds_complex :
    ¬ rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm.HoldsForAllExponentsWithHeads rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm.heads by simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := monomialLogArgument) (by simp [affineLogReductionArgument, monomialLogArgument, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction, affineLogReductionChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction, affineLogReductionChart] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction, affineLogReductionChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 1) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm_not_holds_complex :
    ¬ rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm.HoldsForAllExponentsWithHeads rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm.heads by simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := monomialLogArgument) (by simp [affineLogReductionArgument, monomialLogArgument, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction, affineLogReductionChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction, affineLogReductionChart] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction, affineLogReductionChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 1) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut_not_holds_complex :
    ¬ rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut.HoldsForAllExponentsWithHeads rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut.heads by simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := monomialLogArgument) (by simp [affineLogReductionArgument, monomialLogArgument, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction, affineLogReductionChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction, affineLogReductionChart] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction, affineLogReductionChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 1) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut_not_holds_complex :
    ¬ rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.HoldsForAllExponentsWithHeads rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads by simp [rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := monomialLogArgument) (by simp [affineLogReductionArgument, monomialLogArgument, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction, affineLogReductionChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction, affineLogReductionChart] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction, affineLogReductionChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 1) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut_not_holds_complex :
    ¬ rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.HoldsForAllExponentsWithHeads rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads by simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 0) 1
    (z := monomialLogArgument) (by simp [quadraticLogArgument, monomialLogArgument, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, quadraticLogChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, quadraticLogChart] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, quadraticLogChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 0) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut_not_holds_complex :
    ¬ rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.HoldsForAllExponentsWithHeads rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads by simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 0) 1
    (z := monomialLogArgument) (by simp [quadraticLogArgument, monomialLogArgument, rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut, rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, quadraticLogChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut, rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, quadraticLogChart] at hm
    rcases hm with rfl | h <;> try (rcases h with rfl | rfl)
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut, rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, quadraticLogChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 0) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

end OSR.Rubi
