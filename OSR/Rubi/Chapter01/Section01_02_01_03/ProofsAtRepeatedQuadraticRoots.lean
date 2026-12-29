module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules043To060WithPowersOfLinear
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# The printed reductions at a repeated root of the quadratic

At the sample quadratic `1 + 2 x + x²`, the integrand is regular near `0`.
The written denominator vanishes, even though the source is regular.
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
    Complex.cpow_natCast, one_div, complex_sqrt_eq_zero, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem scale_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem scale_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- Keep the release conditions and the unchanged result. -/
def rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:114"
    conditions := [.gt (.int (-1)) (.var "p"),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The repeated root makes the written result undefined over `ℝ`. -/
theorem rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, scale_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, List.head!]

/-- The repeated root makes the written result undefined over `ℂ`. -/
theorem rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    complex_defined [r, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction, env, hv, hl, hn, hln]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction, env]

/-- Keep the release conditions and the unchanged result. -/
def rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:116"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The repeated root makes the written result undefined over `ℝ`. -/
theorem rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, scale_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, List.head!]

/-- The repeated root makes the written result undefined over `ℂ`. -/
theorem rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    complex_defined [r, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hv, hl, hn, hln]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction, env]

/-- Keep the release conditions and the unchanged result. -/
def rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:122"
    conditions := [.gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.int 1),
      .or (.or (.eq (.var "m") (.int 2)) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
      .or (.or (.eq (.var "p") (.int (-3))) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
      .or (.or (.rat (.var "a")) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
      .or (.or (.rat (.var "b")) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
      .or (.or (.rat (.var "c")) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
      .or (.or (.rat (.var "d")) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
      .or (.or (.rat (.var "e")) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
      .or (.or (.rat (.var "f")) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
      .or (.or (.rat (.var "g")) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The repeated root makes the written result undefined over `ℝ`. -/
theorem rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, scale_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, List.head!]

/-- The repeated root makes the written result undefined over `ℂ`. -/
theorem rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    complex_defined [r, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hv, hl, hn, hln]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction, env]

end OSR.Rubi
