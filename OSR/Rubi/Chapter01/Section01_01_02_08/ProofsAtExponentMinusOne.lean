module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules023To038WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Refutations at exponent minus one

A power-to-power term in the written result divides by `p + 1`.
The witnesses here have regular sources, including an open neighborhood of the point.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    assignmentWithIntegralValues])

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction_not_holds_real :
    ¬ rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction
  let env : String → ℝ := fun s => if s = "m" then -1 else if s = "p" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction, env] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hX : ∀ᶠ v : ℝ in 𝓝 1, 0 < v :=
      (show ContinuousAt (fun v : ℝ => v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ, hX] with v hQ hX
    real_defined [r, rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, hQ, hX, hQ.ne', hX.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction_not_holds_complex :
    ¬ rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction
  let env : String → ℂ := fun s => if s = "m" then -1 else if s = "p" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction, env] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ, hX] with v hQ hX
    complex_defined [r, rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, hQ, hX, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hX]
  · intro Φ
    complex_defined [r, rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction_not_holds_real :
    ¬ rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction
  let env : String → ℝ := fun s => if s = "n" then -1 else if s = "p" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction, env] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hL : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v :=
      (show ContinuousAt (fun v : ℝ => 1 + v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ, hL] with v hQ hL
    real_defined [r, rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, hQ, hL, hQ.ne', hL.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction_not_holds_complex :
    ¬ rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction
  let env : String → ℂ := fun s => if s = "n" then -1 else if s = "p" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction, env] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hL : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ, hL] with v hQ hL
    complex_defined [r, rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, hQ, hL, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hL]
  · intro Φ
    complex_defined [r, rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction, env]

end OSR.Rubi
