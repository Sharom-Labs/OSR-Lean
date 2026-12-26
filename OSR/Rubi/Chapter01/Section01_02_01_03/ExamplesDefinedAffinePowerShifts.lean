module

import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsDefinedAffinePowerShifts

/-! # Defined nonintegral affine powers -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

example : let env : String → ℝ := fun s => if s = "n" then 1/2 else if s = "d" then 2 else 1
    (∀ c ∈ rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real env rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal.body := by
  norm_num [rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal, rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    intValue?_eq_some_iff, Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]

example : let env : String → ℂ := fun s => if s = "n" then 1/2 else if s = "d" then 2 else 1
    (∀ c ∈ rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex env rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.body := by
  norm_num [rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex, rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    intValue?_eq_some_iff, Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]

example : let env : String → ℝ := fun s => if s = "n" then 1/2 else if s = "d" then 2 else 1
    (∀ c ∈ rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real env rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal.body := by
  norm_num [rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal, rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    intValue?_eq_some_iff, Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]

example : let env : String → ℂ := fun s => if s = "n" then 1/2 else if s = "d" then 2 else 1
    (∀ c ∈ rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex env rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.body := by
  norm_num [rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex, rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    intValue?_eq_some_iff, Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
