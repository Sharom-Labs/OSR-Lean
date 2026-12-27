module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules001To027ByExpansion
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_04_03.ProofsLinearWeightedNestedRoot
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Counterexamples to the printed linear-weighted nested root -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "original" => rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm
local notation "copyRule" => rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03

private theorem linear_nested_not_holds_real (useCopy : Bool) :
    ¬ (if useCopy then copyRule else original).HoldsOffAllCuts .real := by
  let v : String → ℝ := nestedLinearSample
  suffices ¬ AntiderivativeHoldsForAllExponents .real PowerExtension.real "x"
      (if useCopy then copyRule else original).conditions (copyRule).body (copyRule).result by
    cases useCopy <;> exact this
  apply not_antiderivativeHoldsForAllExponents_of_result_not_defined v (-1)
  · cases useCopy <;> norm_num [rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm,
      rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      PowerExtension.real, intValue_real_two, Real.rpow_two, v, nestedLinearSample]
  · have hQ : Continuous (fun x : ℝ => 8 + 10 * x + 3 * x ^ 2) := by fun_prop
    have hU : Continuous (fun x : ℝ => 3 + 2 * x + Real.sqrt (8 + 10 * x + 3 * x ^ 2)) := by fun_prop
    have hq : ∀ᶠ x in 𝓝 (-1 : ℝ), 0 < 8 + 10 * x + 3 * x ^ 2 :=
      hQ.continuousAt (lt_mem_nhds (by norm_num))
    have hu : ∀ᶠ x in 𝓝 (-1 : ℝ), 0 < 3 + 2 * x + Real.sqrt (8 + 10 * x + 3 * x ^ 2) :=
      hU.continuousAt (lt_mem_nhds (by norm_num))
    filter_upwards [hq, hu] with x hx hy
    norm_num [rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue_real_two,
      Real.rpow_two, v, nestedLinearSample, hx.le, hy.le]
  · intro H
    have hz := H.1.2.2
    norm_num [evalWithPowers, FieldInterpretation.real, PowerExtension.real, Function.update,
      v, nestedLinearSample] at hz

/-- The printed denominator is zero at `x = -1` with both radicands strictly positive. -/
theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm_not_holds_real :
    ¬ (original).HoldsForAllExponents .real := linear_nested_not_holds_real false
/-- The copied formula has the same zero denominator at `x = -1`, with radicands 1 and 2. -/
theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03_not_holds_real :
    ¬ (copyRule).HoldsForAllExponents .real := linear_nested_not_holds_real true

private theorem linear_nested_not_holds_complex (useCopy : Bool) :
    ¬ (if useCopy then copyRule else original).HoldsOffAllCuts .complex := by
  let v : String → ℂ := nestedLinearSample
  suffices ¬ AntiderivativeHoldsForAllExponents .complex PowerExtension.complex "x"
      (if useCopy then copyRule else original).conditions (copyRule).body (copyRule).result by
    cases useCopy <;> exact this
  apply not_antiderivativeHoldsForAllExponents_of_result_not_defined v (-1)
  · cases useCopy <;> norm_num [rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm,
      rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      PowerExtension.complex, intValue_complex_two, Complex.cpow_ofNat, v, nestedLinearSample]
  · let Q := fun x : ℂ => 8 + 10 * x + 3 * x ^ 2
    let U := fun x : ℂ => 3 + 2 * x + ComplexFunctions.sqrt (Q x)
    have hQ : Continuous Q := by dsimp [Q]; fun_prop
    have hQt : Q (-1) = 1 := by norm_num [Q]
    have hP : Q (-1) ∈ Complex.slitPlane := by rw [hQt]; exact Complex.one_mem_slitPlane
    have hS := (complex_root_sq_eq_and_hasDerivAt (Q (-1)) ⟨intValue_complex_two, .inl hP⟩
      ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hP))).2.continuousAt.comp hQ.continuousAt
    have hU : ContinuousAt U (-1) := (by fun_prop : ContinuousAt (fun x : ℂ => 3 + 2 * x) (-1)).add hS
    have hUt : U (-1) = 2 := by norm_num [U, hQt, complex_sqrt_one]
    have hD : U (-1) ∈ Complex.slitPlane := by rw [hUt]; exact .inl (by norm_num)
    filter_upwards [hQ.continuousAt (Complex.isOpen_slitPlane.mem_nhds hP),
      hU (Complex.isOpen_slitPlane.mem_nhds hD)] with x hx hy
    change 8 + 10 * x + 3 * x ^ 2 ∈ Complex.slitPlane at hx
    change 3 + 2 * x + ComplexFunctions.sqrt (8 + 10 * x + 3 * x ^ 2) ∈ Complex.slitPlane at hy
    norm_num [rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue_complex_two,
      Complex.cpow_ofNat, v, nestedLinearSample, hx, hy]
  · intro H
    have hz := H.1.2.2
    norm_num [evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Function.update,
      v, nestedLinearSample] at hz

/-- The same sample gives two slit-plane radicands and a zero denominator over ℂ. -/
theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm_not_holds_complex :
    ¬ (original).HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| linear_nested_not_holds_complex false
/-- The copied formula also divides by zero at this complex source point, off both radicand cuts. -/
theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03_not_holds_complex :
    ¬ (copyRule).HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| linear_nested_not_holds_complex true

end OSR.Rubi
