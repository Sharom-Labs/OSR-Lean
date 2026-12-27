module

public import OSR.Rubi.Chapter03.Section03_03.ProofsLogarithmProductsWithAffineChart
public import OSR.Rubi.Chapter03.Section03_03.ProofsLogarithmsOverUnscaledAffineDenominator
public import OSR.Rubi.Chapter03.Section03_03.ProofsSharedPartsWithAffineLogarithmChart
public import OSR.Rubi.Chapter03.Section03_03.ProofsTwoAffineLogarithmPowersWithoutOrderTests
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
theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart_not_holds_complex :
    ¬ rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads by simp [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, secondaryMonomialLogChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy]
  · intro v
    norm_num [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart_not_holds_complex :
    ¬ rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.heads by simp [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, secondaryMonomialLogChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction]
  · intro v
    norm_num [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart_not_holds_complex :
    ¬ rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads by simp [rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, secondaryMonomialLogChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts]
  · intro v
    norm_num [rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart_not_holds_complex :
    ¬ rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart.heads by simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction]
  · intro v
    norm_num [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart_not_holds_complex :
    ¬ rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, monomialPowerLogZeroOrderChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy]
  · intro v
    norm_num [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts_not_holds_complex :
    ¬ rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.heads by simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, secondaryMonomialLogChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate]
  · intro v
    norm_num [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart_not_holds_complex :
    ¬ rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads by simp [rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, secondaryMonomialLogChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts]
  · intro v
    norm_num [rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart_not_holds_complex :
    ¬ rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads by simp [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy] at hm
    rcases hm with rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy]
  · intro v
    norm_num [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart_not_holds_complex :
    ¬ rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.heads by simp [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction] at hm
    rcases hm with rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction]
  · intro v
    norm_num [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts_not_holds_complex :
    ¬ rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads by simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy]
  · intro v
    norm_num [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_not_holds_complex :
    ¬ rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads by simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction]
  · intro v
    norm_num [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart_not_holds_complex :
    ¬ rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy]
  · intro v
    norm_num [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_not_holds_complex :
    ¬ rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads by simp [rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction]
  · intro v
    norm_num [rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart_not_holds_complex :
    ¬ rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads by simp [rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 0) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts] at hm
    rcases hm with rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts]
  · intro v
    norm_num [rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart_not_holds_complex :
    ¬ rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads by simp [rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, secondaryMonomialLogChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts]
  · intro v
    norm_num [rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

/-- At `c = -1` and `n = 0`, the listed affine logarithm cut is the constant `-1`. -/
theorem rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart_not_holds_complex :
    ¬ rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads by simp [rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 1) 1
    (z := affinePowerLogArgument) (by simp [rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed, affinePowerLogZeroSlopeChartNamed, secondaryMonomialLogChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts]
  · intro v
    norm_num [rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart, rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts, affinePowerLogArgumentNamed, sample, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.slitPlane]

end OSR.Rubi
