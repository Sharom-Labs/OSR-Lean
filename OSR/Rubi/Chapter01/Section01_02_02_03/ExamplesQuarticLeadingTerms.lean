module

import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsQuarticLeadingOrder
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRealQuarticLeadingTerms

/-! # Nonintegral exponents in the quartic leading term -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private noncomputable def quarter (k : String) : ℝ :=
  if k = "p" then 1 / 4 else if k = "x" then -1 else 1

private noncomputable def third (k : String) : ℝ :=
  if k = "p" then 1 / 3 else if k = "x" then -1 else 1

private noncomputable def complexThird (k : String) : ℂ :=
  if k = "p" then 1 / 3 else 1

example : (∀ c ∈ rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.conditions,
    ConditionHoldsWithPowers .real .real quarter c) ∧
    DefinedWithPowers .real .real quarter rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder.body := by
  norm_num [quarter, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionIntegralLeadingOrder, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_one]

example : (∀ c ∈ rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.conditions,
    ConditionHoldsWithPowers .real .real quarter c) ∧
    DefinedWithPowers .real .real quarter rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder.body := by
  norm_num [quarter, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionIntegralLeadingOrder, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_one]

example : (∀ c ∈ rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.conditions,
    ConditionHoldsWithPowers .complex .complex complexThird c) ∧
    DefinedWithPowers .complex .complex complexThird (undefinedOnBranchCutsOf rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.body rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut.offCutComplex) := by
  norm_num [complexThird, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionLeadingOrderOffCut, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex,
    FieldInterpretation.complex, intValue?_eq_some_iff, Complex.cpow_one,
    undefinedOnBranchCutsOf]

example : (∀ c ∈ rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.conditions,
    ConditionHoldsWithPowers .complex .complex complexThird c) ∧
    DefinedWithPowers .complex .complex complexThird (undefinedOnBranchCutsOf rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.body rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut.offCutComplex) := by
  norm_num [complexThird, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionLeadingOrderOffCut, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex,
    FieldInterpretation.complex, intValue?_eq_some_iff, Complex.cpow_one,
    undefinedOnBranchCutsOf]

example : (∀ c ∈ rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower.conditions,
    ConditionHoldsWithPowers .real .real third c) ∧
    DefinedWithPowers .real .real third rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower.body := by
  norm_num [third, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionPositiveFourthPower, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_one]

example : (∀ c ∈ rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower.conditions,
    ConditionHoldsWithPowers .real .real third c) ∧
    DefinedWithPowers .real .real third rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower.body := by
  norm_num [third, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionPositiveFourthPower, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_one]
