module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules001To023WithPowersOfLinearInArccosOrArcsin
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
def rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted : CalculusRule :=
  { rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction with
    id := rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:19"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .gt (.var "n") (.int 0),
      .or (.int (.var "m")) (.eq (.var "n") (.int 1)),
      .or (.gt (.var "m") (.int (-2))) (.eq (.var "n") (.int 1))] }

/-- The source is regular at `x = 1`, but the written divisor `f (m + 2)` is zero. -/
theorem rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted_not_holds_real :
    ¬ rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "b" then 0 else
    if s = "c" ∨ s = "e" then 0 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction] at hi
    rcases hi with h | h <;> (subst i; rfl)
  · intro k hk
    simp only [r, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h | h <;> subst k
    all_goals real_defined [env, intValue?_eq_some_iff, FieldInterpretation.real]
    all_goals first | exact ⟨1, by norm_num⟩ | exact ⟨2, by norm_num⟩
  · apply eventually_near_one_of_half_lt_lt_two
    intro v hv _
    have hv0 : 0 < v := lt_trans (by norm_num) hv
    real_defined [r, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, hv0]
  · intro Φ
    real_defined [r, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real]

/-- The source is regular at `x = 1`, but the written divisor `f (m + 2)` is zero. -/
theorem rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted_not_holds_complex :
    ¬ rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "b" then 0 else
    if s = "c" ∨ s = "e" then 0 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction] at hi
    rcases hi with h | h <;> (subst i; rfl)
  · intro k hk
    simp only [r, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h | h <;> subst k
    all_goals complex_defined [env, intValue?_eq_some_iff, FieldInterpretation.complex]
    all_goals first | exact ⟨1, by norm_num⟩ | exact ⟨2, by norm_num⟩
  · have hv : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hv] with v hv
    complex_defined [r, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, hv]
  · intro Φ
    complex_defined [r, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAsPrinted, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex]

/-- Keep the original release tests, including the alternative `n = 1`. -/
def rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted : CalculusRule :=
  { rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction with
    id := rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:20"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .gt (.var "n") (.int 0),
      .or (.int (.var "m")) (.eq (.var "n") (.int 1)),
      .or (.gt (.var "m") (.int (-2))) (.eq (.var "n") (.int 1))] }

/-- The source is regular at `x = 1`, but the written divisor `f (m + 2)` is zero. -/
theorem rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted_not_holds_real :
    ¬ rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "b" then 0 else
    if s = "c" ∨ s = "e" then 0 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction] at hi
    rcases hi with h | h <;> (subst i; rfl)
  · intro k hk
    simp only [r, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h | h <;> subst k
    all_goals real_defined [env, intValue?_eq_some_iff, FieldInterpretation.real]
    all_goals first | exact ⟨1, by norm_num⟩ | exact ⟨2, by norm_num⟩
  · apply eventually_near_one_of_half_lt_lt_two
    intro v hv _
    have hv0 : 0 < v := lt_trans (by norm_num) hv
    real_defined [r, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, hv0]
  · intro Φ
    real_defined [r, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real]

/-- The source is regular at `x = 1`, but the written divisor `f (m + 2)` is zero. -/
theorem rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted_not_holds_complex :
    ¬ rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "b" then 0 else
    if s = "c" ∨ s = "e" then 0 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction] at hi
    rcases hi with h | h <;> (subst i; rfl)
  · intro k hk
    simp only [r, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h | h <;> subst k
    all_goals complex_defined [env, intValue?_eq_some_iff, FieldInterpretation.complex]
    all_goals first | exact ⟨1, by norm_num⟩ | exact ⟨2, by norm_num⟩
  · have hv : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hv] with v hv
    complex_defined [r, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, hv]
  · intro Φ
    complex_defined [r, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAsPrinted, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex]

end OSR.Rubi
