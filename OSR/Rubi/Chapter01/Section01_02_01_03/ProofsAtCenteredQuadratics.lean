module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules025To042WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# The printed formulas at a centered quadratic

At the sample quadratic `1 + 2 x + x²`, the integrand is regular near `0`.
The sample `d = e = c = 1`, `a = 1`, `b = 2` makes `b e − 2 c d = 0`.
The written divisor is then zero, independently of `x`.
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

private theorem affine_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- The written formula with just the release conditions. -/
def rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:38"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = "m" then 2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = "m" then 2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReduction, env]

/-- The written formula with just the release conditions. -/
def rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:110"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.var "p") (.int (-1)),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = "m" then 2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = "m" then 2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction, env]

/-- The written formula with just the release conditions. -/
def rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:111"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .or (.or (.gt (.int (-1)) (.var "m")) (.gt (.int 0) (.var "m"))) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)),
      .or (.or (.gt (.int (-1)) (.var "m")) (.gt (.int (-1)) (.var "p"))) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)),
      .or (.or (.or (.nint (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)))) (.gt (.int 0) (.var "m"))) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)),
      .or (.or (.or (.nint (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)))) (.gt (.int (-1)) (.var "p"))) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)),
      .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = "m" then -2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = "m" then -2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction, env]

/-- The written formula with just the release conditions. -/
def rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReduction with
    id := rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:63"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .int (.var "n"),
      .gt (.var "n") (.int 1),
      .gt (.int (-1)) (.var "p"),
      .eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = "n" then 3 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = "n" then 3 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule063LinearPowerTimesQuadraticPowerOverLinearReduction, env]

/-- The written formula with just the release conditions. -/
def rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReduction with
    id := rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:64"
    conditions := [.int (.var "n"),
      .gt (.var "n") (.int 1),
      .gt (.int (-1)) (.var "p"),
      .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = "n" then 3 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source at the centered quadratic does not remove the written divisor. -/
theorem rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = "n" then 3 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule064LinearPowerTimesQuadraticPowerOverLinearReduction, env]

end OSR.Rubi
