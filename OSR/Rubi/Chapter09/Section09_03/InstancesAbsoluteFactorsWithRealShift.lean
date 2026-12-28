module

public import OSR.Rubi.Chapter09.Section09_03.ProofsAbsoluteFactorsWithRealShift

@[expose] public noncomputable section

/-! # Instances for absolute-value rewrites at a nonintegral shift -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- All source bases are positive, and the supplied shift is genuinely nonintegral. -/
def absoluteRealShiftSample (s : String) : ℝ := if s = "p" then 1/2 else 1

def absoluteRealShiftSampleHeads : HeadInterpretation ℝ :=
  { HeadInterpretation.none with
    fn := fun name _ => if name = "k" then 1/3 else 1
    fnDefined := fun _ _ => True }

private theorem half_intValue_none (n : ℤ) : intValue? (1/2 : ℝ) ≠ some n := by
  intro h
  have hn := (intValue?_eq_some_iff _ _).1 h
  have ha : (0 : ℝ) < n := by linarith
  have hb : (n : ℝ) < 1 := by linarith
  have ha' : (0 : ℤ) < n := by exact_mod_cast ha
  have hb' : n < (1 : ℤ) := by exact_mod_cast hb
  omega

theorem rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueFormWithRealShift_instance_real :
    let I := FieldInterpretation.real.withHeadInterpretation absoluteRealShiftSampleHeads
    let P := PowerExtension.realWithHeads absoluteRealShiftSampleHeads
    (∀ c ∈ rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueFormWithRealShift.conditions, ConditionHoldsWithPowers I P absoluteRealShiftSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers I P (Function.update absoluteRealShiftSample "x" x) rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueFormWithRealShift.body := by
  constructor
  · norm_num [rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueFormWithRealShift, absoluteRealShiftSample, absoluteRealShiftSampleHeads,
      ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, half_intValue_none]
  · filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    norm_num [rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueFormWithRealShift, rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueForm, rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting, absoluteRealShiftSample, absoluteRealShiftSampleHeads,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_one, hx, add_pos zero_lt_one hx, add_pos zero_lt_one (add_pos zero_lt_one hx),
      add_pos zero_lt_one (mul_pos hx (add_pos zero_lt_one hx))]

theorem rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueFormWithRealShift_instance_real :
    let I := FieldInterpretation.real.withHeadInterpretation absoluteRealShiftSampleHeads
    let P := PowerExtension.realWithHeads absoluteRealShiftSampleHeads
    (∀ c ∈ rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueFormWithRealShift.conditions, ConditionHoldsWithPowers I P absoluteRealShiftSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers I P (Function.update absoluteRealShiftSample "x" x) rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueFormWithRealShift.body := by
  constructor
  · norm_num [rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueFormWithRealShift, absoluteRealShiftSample, absoluteRealShiftSampleHeads,
      ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, half_intValue_none]
  · filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    norm_num [rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueFormWithRealShift, rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueForm, rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting, absoluteRealShiftSample, absoluteRealShiftSampleHeads,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_one, hx, add_pos zero_lt_one hx, add_pos zero_lt_one (add_pos zero_lt_one hx),
      add_pos zero_lt_one (mul_pos hx (add_pos zero_lt_one hx))]

theorem rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueFormWithRealShift_instance_real :
    let I := FieldInterpretation.real.withHeadInterpretation absoluteRealShiftSampleHeads
    let P := PowerExtension.realWithHeads absoluteRealShiftSampleHeads
    (∀ c ∈ rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueFormWithRealShift.conditions, ConditionHoldsWithPowers I P absoluteRealShiftSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers I P (Function.update absoluteRealShiftSample "x" x) rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueFormWithRealShift.body := by
  constructor
  · norm_num [rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueFormWithRealShift, absoluteRealShiftSample, absoluteRealShiftSampleHeads,
      ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, half_intValue_none]
  · filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    norm_num [rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueFormWithRealShift, rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueForm, rubi09_03Rule042FunctionTimesFunctionPowerRewriting, absoluteRealShiftSample, absoluteRealShiftSampleHeads,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_one, hx, add_pos zero_lt_one hx, add_pos zero_lt_one (add_pos zero_lt_one hx),
      add_pos zero_lt_one (mul_pos hx (add_pos zero_lt_one hx))]

theorem rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueFormWithRealShift_instance_real :
    let I := FieldInterpretation.real.withHeadInterpretation absoluteRealShiftSampleHeads
    let P := PowerExtension.realWithHeads absoluteRealShiftSampleHeads
    (∀ c ∈ rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueFormWithRealShift.conditions, ConditionHoldsWithPowers I P absoluteRealShiftSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers I P (Function.update absoluteRealShiftSample "x" x) rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueFormWithRealShift.body := by
  constructor
  · norm_num [rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueFormWithRealShift, absoluteRealShiftSample, absoluteRealShiftSampleHeads,
      ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, half_intValue_none]
  · filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    norm_num [rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueFormWithRealShift, rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueForm, rubi09_03Rule043FunctionTimesBinomialPowerRewriting, absoluteRealShiftSample, absoluteRealShiftSampleHeads,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_one, hx, add_pos zero_lt_one hx, add_pos zero_lt_one (add_pos zero_lt_one hx),
      add_pos zero_lt_one (mul_pos hx (add_pos zero_lt_one hx))]

theorem rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueFormWithRealShift_instance_real :
    let I := FieldInterpretation.real.withHeadInterpretation absoluteRealShiftSampleHeads
    let P := PowerExtension.realWithHeads absoluteRealShiftSampleHeads
    (∀ c ∈ rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueFormWithRealShift.conditions, ConditionHoldsWithPowers I P absoluteRealShiftSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers I P (Function.update absoluteRealShiftSample "x" x) rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueFormWithRealShift.body := by
  constructor
  · norm_num [rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueFormWithRealShift, absoluteRealShiftSample, absoluteRealShiftSampleHeads,
      ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, half_intValue_none]
  · filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    norm_num [rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueFormWithRealShift, rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueForm, rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting, absoluteRealShiftSample, absoluteRealShiftSampleHeads,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_one, hx, add_pos zero_lt_one hx, add_pos zero_lt_one (add_pos zero_lt_one hx),
      add_pos zero_lt_one (mul_pos hx (add_pos zero_lt_one hx))]

theorem rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueFormWithRealShift_instance_real :
    let I := FieldInterpretation.real.withHeadInterpretation absoluteRealShiftSampleHeads
    let P := PowerExtension.realWithHeads absoluteRealShiftSampleHeads
    (∀ c ∈ rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueFormWithRealShift.conditions, ConditionHoldsWithPowers I P absoluteRealShiftSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers I P (Function.update absoluteRealShiftSample "x" x) rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueFormWithRealShift.body := by
  constructor
  · norm_num [rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueFormWithRealShift, absoluteRealShiftSample, absoluteRealShiftSampleHeads,
      ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, half_intValue_none]
  · filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    norm_num [rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueFormWithRealShift, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueForm, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting, absoluteRealShiftSample, absoluteRealShiftSampleHeads,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_one, hx, add_pos zero_lt_one hx, add_pos zero_lt_one (add_pos zero_lt_one hx),
      add_pos zero_lt_one (mul_pos hx (add_pos zero_lt_one hx))]

end OSR.Rubi
