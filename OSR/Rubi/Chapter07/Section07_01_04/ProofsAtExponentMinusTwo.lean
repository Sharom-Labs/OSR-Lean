module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
The printed test admits `m = -2` through its `n = 1` alternative. Its
integration-by-parts recurrence then divides by zero, even at ordinary points.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, intValue?_eq_some_iff,
    Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_natCast, Complex.cpow_neg_one,
    assignmentWithIntegralValues, List.lookup, List.head!])

/-- Keep the original release tests, including the alternative `n = 1`. -/
def rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted : CalculusRule :=
  { rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction with
    id := rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m:10"
    conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
      .int (.var "n"), .gt (.var "n") (.int 0),
      .or (.int (.var "m")) (.eq (.var "n") (.int 1)),
      .or (.gt (.var "m") (.int (-2))) (.eq (.var "n") (.int 1))] }

/-- The source is regular at `x = 1`, but the written divisor `f (m + 2)` is zero. -/
theorem rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted_not_holds_real :
    ¬ rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "b" then 0 else
    if s = "c" ∨ s = "e" then 0 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction] at hi
    rcases hi with h | h <;> (subst i; rfl)
  · intro k hk
    simp only [r, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h | h | h <;> subst k
    all_goals real_defined [env, intValue?_eq_some_iff, FieldInterpretation.real]
    all_goals first | exact ⟨1, by norm_num⟩ | exact ⟨2, by norm_num⟩
  · apply eventually_near_one_of_half_lt_lt_two
    intro v hv _
    have hv0 : 0 < v := lt_trans (by norm_num) hv
    real_defined [r, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, hv0]
  · intro Φ
    real_defined [r, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real]

/-- The source is regular at `x = 1`, but the written divisor `f (m + 2)` is zero. -/
theorem rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted_not_holds_complex :
    ¬ rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "b" then 0 else
    if s = "c" ∨ s = "e" then 0 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction] at hi
    rcases hi with h | h <;> (subst i; rfl)
  · intro k hk
    simp only [r, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h | h | h <;> subst k
    all_goals complex_defined [env, intValue?_eq_some_iff, FieldInterpretation.complex]
    all_goals first | exact ⟨1, by norm_num⟩ | exact ⟨2, by norm_num⟩
  · have hv : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hv] with v hv
    complex_defined [r, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, hv]
  · intro Φ
    complex_defined [r, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAsPrinted, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex]

end OSR.Rubi
