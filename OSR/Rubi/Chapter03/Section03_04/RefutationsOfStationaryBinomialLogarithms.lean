module

public import OSR.Rubi.Chapter03.Section03_04.ProofsBinomialPowerLogCharts
import OSR.Rubi.Chapter03.StationaryLogarithmCuts

@[expose] public section

/-! # Stationary logarithm cuts in the binomial power charts

A source that contains the principal logarithm of a negative constant can
have a value throughout a neighborhood. Listing that argument as a cut
cannot give a thin cut on this neighborhood.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sample (g : ℂ) (s : String) : ℂ :=
  if s = "c" then -1 else if s = "p" ∨ s = "b" ∨ s = "e" then 0 else if s = "g" then g else 1

private def sampleHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

private theorem sample_cut (g : ℂ) (v : ℂ) :
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation sampleHeads) (PowerExtension.complexWithHeads sampleHeads)
      (Function.update (sample g) "x" v) binomialPowerLogArgument ∉ Complex.slitPlane := by
  norm_num [binomialPowerLogArgument, sample, evalWithPowers, PowerExtension.complexWithHeads,
    Complex.cpow_zero, Complex.slitPlane]

/-- The listed cut is the constant `-1` when `c = -1` and `p = 0`. -/
theorem rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart_not_holds_complex :
    ¬ rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart.HoldsForAllExponentsWithHeads rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads .complex := by
  have hE : sampleHeads.Admits HeadSemantics.complex rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads := by
    simp [rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads, rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors.heads, rubi03_04Rule002LogOfBinomialPowerReductionListCopy.heads, HeadInterpretation.Admits]
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1) 1
    (z := binomialPowerLogArgument) (by simp [rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart, rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule002LogOfBinomialPowerReductionListCopy, binomialPowerLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart, rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule002LogOfBinomialPowerReductionListCopy] at hm
    rcases hm with rfl | rfl
    all_goals norm_num [sample, binomialPowerLogSampleChart, binomialPowerLogConstantChart, binomialPowerLogInSlit, binomialPowerLogMoves, binomialPowerLogSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart, rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule002LogOfBinomialPowerReductionListCopy, sampleHeads, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, HeadInterpretation.none]
  · exact sample_cut 1

/-- The listed cut is the constant `-1` when `c = -1` and `p = 0`. -/
theorem rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart_not_holds_complex :
    ¬ rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart.HoldsForAllExponentsWithHeads rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart.heads .complex := by
  have hE : sampleHeads.Admits HeadSemantics.complex rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart.heads := by
    simp [rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart.heads, rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors.heads, rubi03_04Rule002LogOfBinomialPowerReduction.heads, HeadInterpretation.Admits]
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1) 1
    (z := binomialPowerLogArgument) (by simp [rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart, rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule002LogOfBinomialPowerReduction, binomialPowerLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart, rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule002LogOfBinomialPowerReduction] at hm
    rcases hm with rfl | rfl
    all_goals norm_num [sample, binomialPowerLogSampleChart, binomialPowerLogConstantChart, binomialPowerLogInSlit, binomialPowerLogMoves, binomialPowerLogSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart, rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule002LogOfBinomialPowerReduction, sampleHeads, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, HeadInterpretation.none]
  · exact sample_cut 1

/-- The listed cut is the constant `-1` when `c = -1` and `p = 0`. -/
theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart_not_holds_complex :
    ¬ rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.HoldsForAllExponentsWithHeads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads .complex := by
  have hE : sampleHeads.Admits HeadSemantics.complex rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads := by
    simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.heads, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.heads, HeadInterpretation.Admits]
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1) 1
    (z := binomialPowerLogArgument) (by simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy, binomialPowerLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy] at hm
    rcases hm with rfl | rfl
    all_goals norm_num [sample, binomialPowerLogSampleChart, binomialPowerLogConstantChart, binomialPowerLogInSlit, binomialPowerLogMoves, binomialPowerLogSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy, sampleHeads, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, HeadInterpretation.none]
  · exact sample_cut 1

/-- The listed cut is the constant `-1` when `c = -1` and `p = 0`. -/
theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart_not_holds_complex :
    ¬ rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart.HoldsForAllExponentsWithHeads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads .complex := by
  have hE : sampleHeads.Admits HeadSemantics.complex rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads := by
    simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors.heads, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.heads, HeadInterpretation.Admits]
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1) 1
    (z := binomialPowerLogArgument) (by simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction, binomialPowerLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction] at hm
    rcases hm with rfl | rfl
    all_goals norm_num [sample, binomialPowerLogSampleChart, binomialPowerLogConstantChart, binomialPowerLogInSlit, binomialPowerLogMoves, binomialPowerLogSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction, sampleHeads, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, HeadInterpretation.none]
  · exact sample_cut 1

/-- The listed cut is the constant `-1` when `c = -1` and `p = 0`. -/
theorem rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart_not_holds_complex :
    ¬ rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.HoldsForAllExponentsWithHeads rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads .complex := by
  have hE : sampleHeads.Admits HeadSemantics.complex rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads := by
    simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.heads, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy.heads, HeadInterpretation.Admits]
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1) 1
    (z := binomialPowerLogArgument) (by simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy, binomialPowerLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, binomialPowerLogSampleChart, binomialPowerLogConstantChart, binomialPowerLogInSlit, binomialPowerLogMoves, binomialPowerLogSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy, sampleHeads, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, HeadInterpretation.none]
  · exact sample_cut 1

/-- The listed cut is the constant `-1` when `c = -1` and `p = 0`. -/
theorem rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart_not_holds_complex :
    ¬ rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart.HoldsForAllExponentsWithHeads rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads .complex := by
  have hE : sampleHeads.Admits HeadSemantics.complex rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads := by
    simp [rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors.heads, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.heads, HeadInterpretation.Admits]
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1) 1
    (z := binomialPowerLogArgument) (by simp [rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction, binomialPowerLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction] at hm
    rcases hm with rfl | rfl | rfl
    all_goals norm_num [sample, binomialPowerLogSampleChart, binomialPowerLogConstantChart, binomialPowerLogInSlit, binomialPowerLogMoves, binomialPowerLogSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction, sampleHeads, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, HeadInterpretation.none]
  · exact sample_cut 1

/-- The listed cut is the constant `-1` when `c = -1` and `p = 0`. -/
theorem rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart_not_holds_complex :
    ¬ rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart.HoldsForAllExponentsWithHeads rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart.heads .complex := by
  have hE : sampleHeads.Admits HeadSemantics.complex rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart.heads := by
    simp [rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart.heads, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions.heads, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts.heads, HeadInterpretation.Admits]
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 0) 1
    (z := binomialPowerLogArgument) (by simp [rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts, binomialPowerLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts] at hm
    rcases hm with rfl | rfl
    all_goals norm_num [sample, binomialPowerLogSampleChart, binomialPowerLogConstantChart, binomialPowerLogInSlit, binomialPowerLogMoves, binomialPowerLogSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts, sampleHeads, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, HeadInterpretation.none]
  · exact sample_cut 0

/-- The listed cut is the constant `-1` when `c = -1` and `p = 0`. -/
theorem rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart_not_holds_complex :
    ¬ rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.HoldsForAllExponentsWithHeads rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads .complex := by
  have hE : sampleHeads.Admits HeadSemantics.complex rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads := by
    simp [rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.heads, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.heads, HeadInterpretation.Admits]
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1) 1
    (z := binomialPowerLogArgument) (by simp [rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts, binomialPowerLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts] at hm
    rcases hm with rfl | rfl
    all_goals norm_num [sample, binomialPowerLogSampleChart, binomialPowerLogConstantChart, binomialPowerLogInSlit, binomialPowerLogMoves, binomialPowerLogSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts, sampleHeads, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, HeadInterpretation.none]
  · exact sample_cut 1

/-- The listed cut is the constant `-1` when `c = -1` and `p = 0`. -/
theorem rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart_not_holds_complex :
    ¬ rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.HoldsForAllExponentsWithHeads rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads .complex := by
  have hE : sampleHeads.Admits HeadSemantics.complex rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads := by
    simp [rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.heads, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.heads, HeadInterpretation.Admits]
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1) 1
    (z := binomialPowerLogArgument) (by simp [rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts, binomialPowerLogArgument]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts] at hm
    rcases hm with rfl | rfl
    all_goals norm_num [sample, binomialPowerLogSampleChart, binomialPowerLogConstantChart, binomialPowerLogInSlit, binomialPowerLogMoves, binomialPowerLogSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.cpow_zero, Complex.cpow_one,
      intValue?_eq_some_iff]
  · stationary_weight_domain with sample [rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts, sampleHeads, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, HeadInterpretation.none]
  · exact sample_cut 1

end OSR.Rubi
