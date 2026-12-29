module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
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

private theorem eventually_slit {f : ℂ → ℂ} (hf : ContinuousAt f 1) (h₁ : f 1 ∈ Complex.slitPlane) :
    ∀ᶠ v in 𝓝 1, f v ∈ Complex.slitPlane :=
  hf.eventually (Complex.isOpen_slitPlane.mem_nhds h₁)

/-- Keep the original release tests, including the alternative `n = 1`. -/
def rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted : CalculusRule :=
  { rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction with
    id := rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m:15"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .int (.var "n"), .gt (.var "n") (.int 0),
      .or (.int (.var "m")) (.eq (.var "n") (.int 1)),
      .or (.gt (.var "m") (.int (-2))) (.eq (.var "n") (.int 1))] }

/-- The source is regular at `x = 1`, but the written divisor `f (m + 2)` is zero. -/
theorem rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted_not_holds_real :
    ¬ rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "b" then 0 else
    if s = "c" then 2 else if s = "d" then -1 else if s = "e" then 4 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction] at hi
    rcases hi with h | h <;> (subst i; rfl)
  · intro k hk
    simp only [r, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h | h | h <;> subst k
    all_goals real_defined [env, intValue?_eq_some_iff, FieldInterpretation.real]
    all_goals first | exact ⟨1, by norm_num⟩ | exact ⟨2, by norm_num⟩
  · apply eventually_near_one_of_half_lt_lt_two
    intro v hv _
    have hv0 : 0 < v := lt_trans (by norm_num) hv
    real_defined [r, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, hv0]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hv.le) (show 0 ≤ v + 1/2 by linarith)]
  · intro Φ
    real_defined [r, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real]

/-- The source is regular at `x = 1`, but the written divisor `f (m + 2)` is zero. -/
theorem rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted_not_holds_complex :
    ¬ rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "b" then 0 else
    if s = "c" then 2 else if s = "d" then -1 else if s = "e" then 4 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction] at hi
    rcases hi with h | h <;> (subst i; rfl)
  · intro k hk
    simp only [r, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h | h | h <;> subst k
    all_goals complex_defined [env, intValue?_eq_some_iff, FieldInterpretation.complex]
    all_goals first | exact ⟨1, by norm_num⟩ | exact ⟨2, by norm_num⟩
  · have hv := eventually_slit (f := fun v => v) continuousAt_id (by simp)
    have ha := eventually_slit (f := fun v => 2 * v - 1) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])
    have hb := eventually_slit (f := fun v => -1 + 4 * v ^ 2) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])
    filter_upwards [hv, ha, hb] with v hv ha hb
    complex_defined [r, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, hv, ha, hb]
  · intro Φ
    complex_defined [r, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex]

/-- Keep the original release tests, including the alternative `n = 1`. -/
def rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted : CalculusRule :=
  { rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction with
    id := rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m:16"
    conditions := [.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1")),
    .eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2")),
      .int (.var "n"), .gt (.var "n") (.int 0),
      .or (.int (.var "m")) (.eq (.var "n") (.int 1)),
      .or (.gt (.var "m") (.int (-2))) (.eq (.var "n") (.int 1))] }

/-- The source is regular at `x = 1`, but the written divisor `f (m + 2)` is zero. -/
theorem rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted_not_holds_real :
    ¬ rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "b" then 0 else
    if s = "c" ∨ s = "e1" ∨ s = "e2" then 2 else if s = "d2" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction] at hi
    rcases hi with h | h <;> (subst i; rfl)
  · intro k hk
    simp only [r, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h | h | h | h <;> subst k
    all_goals real_defined [env, intValue?_eq_some_iff, FieldInterpretation.real]
    all_goals first | exact ⟨1, by norm_num⟩ | exact ⟨2, by norm_num⟩
  · apply eventually_near_one_of_half_lt_lt_two
    intro v hv _
    have hv0 : 0 < v := lt_trans (by norm_num) hv
    real_defined [r, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, hv0]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hv.le) (show 0 ≤ v + 1/2 by linarith)]
  · intro Φ
    real_defined [r, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real]

/-- The source is regular at `x = 1`, but the written divisor `f (m + 2)` is zero. -/
theorem rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted_not_holds_complex :
    ¬ rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "b" then 0 else
    if s = "c" ∨ s = "e1" ∨ s = "e2" then 2 else if s = "d2" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction] at hi
    rcases hi with h | h <;> (subst i; rfl)
  · intro k hk
    simp only [r, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h | h | h | h <;> subst k
    all_goals complex_defined [env, intValue?_eq_some_iff, FieldInterpretation.complex]
    all_goals first | exact ⟨1, by norm_num⟩ | exact ⟨2, by norm_num⟩
  · have hv := eventually_slit (f := fun v => v) continuousAt_id (by simp)
    have ha := eventually_slit (f := fun v => 2 * v - 1) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])
    have hb := eventually_slit (f := fun v => 1 + 2 * v) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])
    have hc := ha.mono fun v h => by simpa [sub_eq_add_neg, add_comm] using h
    filter_upwards [hv, ha, hb, hc] with v hv ha hb hc
    complex_defined [r, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, hv, ha, hb, hc]
  · intro Φ
    complex_defined [r, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAsPrinted, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex]

end OSR.Rubi
