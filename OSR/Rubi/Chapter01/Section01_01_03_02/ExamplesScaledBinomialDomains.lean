module

import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsScaledBinomialRatios
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsScaledMonomialRatiosOffCut

/-! # Defined points for scaled binomial quotients -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private noncomputable def realEnv : String → ℝ
  | "c" | "n" => 2
  | "m" => 1 / 2
  | _ => 1

private noncomputable def complexEnv : String → ℂ
  | "c" => -1
  | "x" => Complex.I
  | "n" => 2
  | "m" => 1 / 2
  | "a" | "a1" | "a2" => 3
  | _ => 1

private def RealSample (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real realEnv c) ∧
    DefinedWithPowers .real .real realEnv r.body

private def ComplexSample (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex .complex complexEnv c) ∧
    DefinedWithPowers .complex .complex complexEnv r.body ∧
    ∀ e ∈ r.offCutComplex, evalWithPowers .complex .complex complexEnv e ∈ Complex.slitPlane

example : RealSample rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatio := by
  norm_num [RealSample, realEnv, rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatio, rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff]

example : ComplexSample rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts := by
  norm_num [ComplexSample, complexEnv, rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts, rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.complex, Complex.mem_slitPlane_iff]

example : RealSample rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatio := by
  norm_num [RealSample, realEnv, rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatio, rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff]

example : ComplexSample rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts := by
  norm_num [ComplexSample, complexEnv, rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts, rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.complex, Complex.mem_slitPlane_iff]

example : RealSample rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatio := by
  norm_num [RealSample, realEnv, rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatio, rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff]

example : ComplexSample rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts := by
  norm_num [ComplexSample, complexEnv, rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts, rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.complex, Complex.mem_slitPlane_iff]

example : RealSample rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatio := by
  norm_num [RealSample, realEnv, rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatio, rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff]

example : ComplexSample rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts := by
  norm_num [ComplexSample, complexEnv, rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts, rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.complex, Complex.mem_slitPlane_iff]

example : RealSample rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatio := by
  norm_num [RealSample, realEnv, rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatio, rubi01_01_03_02Rule102XPowerOverBinomialRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff]

example : ComplexSample rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatioAwayFromBranchCuts := by
  norm_num [ComplexSample, complexEnv, rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatioAwayFromBranchCuts, rubi01_01_03_02Rule102XPowerOverBinomialRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.complex, Complex.mem_slitPlane_iff]

example : RealSample rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatio := by
  norm_num [RealSample, realEnv, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatio, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff]

example : ComplexSample rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts := by
  norm_num [ComplexSample, complexEnv, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.complex, Complex.mem_slitPlane_iff]

example : RealSample rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatio := by
  norm_num [RealSample, realEnv, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatio, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff]

example : ComplexSample rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts := by
  norm_num [ComplexSample, complexEnv, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.complex, Complex.mem_slitPlane_iff]
