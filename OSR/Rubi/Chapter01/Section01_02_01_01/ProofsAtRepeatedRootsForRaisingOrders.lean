module

public import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsQuadraticOnlyRecurrences
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# The written affine and quadratic order-raising reductions at a double root

At the sample quadratic `1 + 2 x + x²`, the integrand is regular near `0`.
The written result divides by the discriminant, which vanishes identically.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 2 * v + v ^ 2 := by
  have h : ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 0 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

/-- The release reduction has no discriminant guard. -/
def rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_01Rule014QuadraticPowerReduction with
    id := rubi01_02_01_01Rule014QuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:14"
    conditions := [.int (.var "p"),
      .gt (.int (-1)) (.var "p"),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The repeated root makes the written ℝ result undefined, although the source is regular near zero. -/
theorem rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted, rubi01_02_01_01Rule014QuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted, rubi01_02_01_01Rule014QuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real] with v hv
    real_defined [r, rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted, rubi01_02_01_01Rule014QuadraticPowerReduction, env, Function.update, hv, hv.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted, rubi01_02_01_01Rule014QuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The repeated root makes the written ℂ result undefined, although the source is regular near zero. -/
theorem rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted, rubi01_02_01_01Rule014QuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted, rubi01_02_01_01Rule014QuadraticPowerReduction, env]
  · filter_upwards [sample_complex] with v hv
    complex_defined [r, rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted, rubi01_02_01_01Rule014QuadraticPowerReduction, env, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted, rubi01_02_01_01Rule014QuadraticPowerReduction, env]

/-- Use the complementary recurrence, which lowers the order instead of raising it.
Its divisor is already nonzero under the written selectors `c ≠ 0` and `p < -1`. -/
def rubi01_02_01_01Rule014QuadraticPowerReductionAsPrintedByLoweringOrder : CalculusRule :=
  { rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted with
    id := rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted.id ++ "ByLoweringOrder"
    result := rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor.result
    integrals := rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor.integrals
    conditions := rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted.conditions }

theorem rubi01_02_01_01Rule014QuadraticPowerReductionAsPrintedByLoweringOrder_holds_real :
    rubi01_02_01_01Rule014QuadraticPowerReductionAsPrintedByLoweringOrder.HoldsForAllExponents .real :=
  ReductionHoldsForAllExponents.of_implied_conditions (strong := rubi01_02_01_01Rule014QuadraticPowerReductionAsPrintedByLoweringOrder.conditions)
    (by
      intro env hc
      have hp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_01Rule014QuadraticPowerReductionAsPrintedByLoweringOrder, rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted])
      have hc0 := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_01Rule014QuadraticPowerReductionAsPrintedByLoweringOrder, rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted])
      simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real] at hp hc0
      intro c h
      simp [rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor] at h
      rcases h with rfl | rfl
      · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc0
      · simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
        linarith
    ) (rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor_holds_of_laws InterpretationLaws.real)

theorem rubi01_02_01_01Rule014QuadraticPowerReductionAsPrintedByLoweringOrder_holds_complex :
    rubi01_02_01_01Rule014QuadraticPowerReductionAsPrintedByLoweringOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  ReductionHoldsForAllExponents.of_implied_conditions (strong := rubi01_02_01_01Rule014QuadraticPowerReductionAsPrintedByLoweringOrder.conditions)
    (by
      intro env hc
      have hp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_01Rule014QuadraticPowerReductionAsPrintedByLoweringOrder, rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted])
      have hc0 := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_01Rule014QuadraticPowerReductionAsPrintedByLoweringOrder, rubi01_02_01_01Rule014QuadraticPowerReductionAsPrinted])
      simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex] at hp hc0
      intro c h
      simp [rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor] at h
      rcases h with rfl | rfl
      · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc0
      · simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
        intro hz
        have h := congrArg Complex.re hz
        simp at h
        linarith only [hp.2, h]
    ) (rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor_holds_of_laws InterpretationLaws.complex)

end OSR.Rubi
