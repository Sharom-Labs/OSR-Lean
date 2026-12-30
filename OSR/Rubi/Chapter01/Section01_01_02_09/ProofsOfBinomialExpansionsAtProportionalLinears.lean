module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules066To090WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Coincident affine factors in the written reductions

The source is regular near `0` even when the two affine factors coincide.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem principal_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : ComplexFunctions.sqrt z ≠ 0 := by
  simp [ComplexFunctions.sqrt, Complex.cpow_eq_zero_iff, hz]

private theorem base_0_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + v :=
  (show ContinuousAt (fun v : ℝ => 1 + v) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_0_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_1_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_1_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written expression under its original selectors. -/
def rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion with
    id := rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:156"
    conditions := [.rat (.var "p"),
      .nint (.var "p"),
      .gt (.var "p") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0)] }

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then (1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    refine ⟨⟨(1 / 2 : ℚ), by norm_num⟩, ?_⟩
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℝ) * (z : ℝ) = 1 by linear_combination -2 * hz)
    omega
  · filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then (1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, intValue?_eq_some_iff]
    refine ⟨⟨(1 / 2 : ℚ), by norm_num⟩, ?_⟩
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℂ) * (z : ℂ) = 1 by linear_combination -2 * hz)
    omega
  · filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, intValue?_eq_some_iff]

/-- The written expression under its original selectors. -/
def rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion with
    id := rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:174"
    conditions := [.nint (.var "n"),
      .nint (.var "p"),
      .gt (.var "p") (.int 0),
      .gt (.int (-1)) (.var "n"),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then (1 / 2) else if s = "n" then (-3 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    constructor
    · intro z hz
      have hodd : (2 * z : ℤ) = -3 := by
        exact_mod_cast (show (2 : ℝ) * (z : ℝ) = -3 by linear_combination -2 * hz)
      omega
    · intro z hz
      have hodd : (2 * z : ℤ) = 1 := by
        exact_mod_cast (show (2 : ℝ) * (z : ℝ) = 1 by linear_combination -2 * hz)
      omega
  · filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then (1 / 2) else if s = "n" then (-3 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, intValue?_eq_some_iff]
    constructor
    · intro z hz
      have hodd : (2 * z : ℤ) = -3 := by
        exact_mod_cast (show (2 : ℂ) * (z : ℂ) = -3 by linear_combination -2 * hz)
      omega
    · intro z hz
      have hodd : (2 * z : ℤ) = 1 := by
        exact_mod_cast (show (2 : ℂ) * (z : ℂ) = 1 by linear_combination -2 * hz)
      omega
  · filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, intValue?_eq_some_iff]

end OSR.Rubi
