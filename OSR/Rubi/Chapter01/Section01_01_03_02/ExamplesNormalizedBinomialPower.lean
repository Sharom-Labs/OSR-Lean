module

import OSR.FractionalPower.Toolkit
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsNormalizedBinomialOffCut
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsNormalizedBinomialPower

/-! # Defined points outside the original selection regions -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

example : RealSample (fun
    | "a" => 2
    | "b" => 0
    | "p" => 1/2
    | _ => 1) rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale := by
  norm_num [RealSample, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]

private noncomputable def complexEnv : String → ℂ
  | "a" => -1
  | "x" => Complex.I
  | "p" => 1/2
  | _ => 1

example : (∀ c ∈ rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingNormalizedQuotient.conditions,
      ConditionHoldsWithPowers .complex .complex complexEnv c) ∧
    DefinedWithPowers .complex .complex complexEnv rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingNormalizedQuotient.body ∧
    (∀ e ∈ rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingNormalizedQuotient.offCutComplex, evalWithPowers .complex .complex complexEnv e ∈ Complex.slitPlane) := by
  norm_num [complexEnv, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingNormalizedQuotient, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, PowerDerivativeLaws.complex.pow_int,
    Complex.mem_slitPlane_iff, Complex.add_im, Complex.add_re, Complex.neg_im, zpow_neg_one, Complex.cpow_neg_one]
