module

public import OSR.Rubi.Chapter03.Section03_03.ProofsAffineLogarithmPartsWithChart
public import OSR.Rubi.Chapter03.Section03_03.ProofsAffineLogarithmRecurrencesWithoutOrderTests
public import OSR.Rubi.Chapter03.Section03_03.ProofsLogarithmsOverUnscaledAffineDenominator
public import OSR.Rubi.Chapter03.Section03_03.ProofsSharedPartsWithAffineLogarithmChart
public import OSR.Rubi.Chapter03.Section03_03.ProofsWeightedAffineLogarithmsWithOrderCharts
import OSR.Rubi.Chapter03.StationaryLogarithmCuts

@[expose] public section

/-! # Stationary cut of a logarithm of an affine power

At order zero the source has a principal logarithm, even at a negative scale.
The explicit slit condition, however, would exclude every nearby point.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sample (m r g : ℂ) (s : String) : ℂ :=
  if s = "c" then -1 else if s = "n" ∨ s = "b" ∨ s = "g1" ∨ s = "g2" then 0
  else if s = "m" then m else if s = "r" then r else if s = "g" then g else 1

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator_not_holds_complex :
    ¬ rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.HoldsForAllExponentsWithHeads rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.heads by simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction]
  · intro v
    norm_num [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator_not_holds_complex :
    ¬ rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.HoldsForAllExponentsWithHeads rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads by simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction]
  · intro v
    norm_num [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart_not_holds_complex :
    ¬ rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads by simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy]
  · intro v
    norm_num [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator_not_holds_complex :
    ¬ rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.HoldsForAllExponentsWithHeads rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.heads by simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction]
  · intro v
    norm_num [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator_not_holds_complex :
    ¬ rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.HoldsForAllExponentsWithHeads rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads by simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction]
  · intro v
    norm_num [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart_not_holds_complex :
    ¬ rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.heads by simp [rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 0) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart, rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart, rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart, rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction]
  · intro v
    norm_num [rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart, rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_not_holds_complex :
    ¬ rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads by simp [rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction]
  · intro v
    norm_num [rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart_not_holds_complex :
    ¬ rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.heads by simp [rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart, rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart, rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart, rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts]
  · intro v
    norm_num [rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart, rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts_not_holds_complex :
    ¬ rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads by simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 0 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate]
  · intro v
    norm_num [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart_not_holds_complex :
    ¬ rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads by simp [rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 0) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts] at hm
    rcases hm with rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts]
  · intro v
    norm_num [rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

end OSR.Rubi
