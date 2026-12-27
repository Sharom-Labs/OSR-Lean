module

public import OSR.Rubi.Chapter03.Section03_01_04.ProofsReciprocalBinomialLogarithmCharts
import OSR.Rubi.Chapter03.StationaryLogarithmCuts

@[expose] public section

/-! # Stationary logarithm cuts in the reciprocal binomial charts

A source that contains the principal logarithm of a negative constant can
have a value throughout a neighborhood. Listing that argument as a cut
cannot give a thin cut on this neighborhood.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sample (s : String) : ℂ :=
  if s = "c" then -1 else if s = "n" ∨ s = "b" ∨ s = "m" then 0 else 1

/-- The listed cut is the constant `-1` when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart_not_holds_complex :
    ¬ rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart.heads by simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart.heads, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE sample 1
    (z := monomialLogArgument) (by simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5, monomialLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [sample, monomialLogChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5]
  · exact monomialLogArgument_not_slit_at_zero_order sample (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The listed cut is the constant `-1` when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart_not_holds_complex :
    ¬ rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.heads by simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.heads, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE sample 1
    (z := monomialLogArgument) (by simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05, monomialLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [sample, monomialLogChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05]
  · exact monomialLogArgument_not_slit_at_zero_order sample (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The listed cut is the constant `-1` when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart_not_holds_complex :
    ¬ rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart.heads by simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart.heads, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE sample 1
    (z := monomialLogArgument) (by simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy, monomialLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [sample, monomialLogChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy]
  · exact monomialLogArgument_not_slit_at_zero_order sample (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The listed cut is the constant `-1` when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart_not_holds_complex :
    ¬ rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart.heads by simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart.heads, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE sample 1
    (z := monomialLogArgument) (by simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction, monomialLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [sample, monomialLogChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction]
  · exact monomialLogArgument_not_slit_at_zero_order sample (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The listed cut is the constant `-1` when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart_not_holds_complex :
    ¬ rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.HoldsForAllExponentsWithHeads rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.heads by simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.heads, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE sample 1
    (z := monomialLogArgument) (by simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05, monomialLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals norm_num [sample, monomialLogChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05]
  · exact monomialLogArgument_not_slit_at_zero_order sample (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

/-- The listed cut is the constant `-1` when `c = -1` and `n = 0`. -/
theorem rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart_not_holds_complex :
    ¬ rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart.HoldsForAllExponentsWithHeads rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart.heads by simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart.heads, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE sample 1
    (z := monomialLogArgument) (by simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction, monomialLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals norm_num [sample, monomialLogChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction]
  · exact monomialLogArgument_not_slit_at_zero_order sample (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

end OSR.Rubi
