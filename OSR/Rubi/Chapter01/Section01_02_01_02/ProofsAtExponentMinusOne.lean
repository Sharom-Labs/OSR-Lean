module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules084To128WithRootsOfQuadraticAndGeneralForms
import Mathlib.Data.String.Basic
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

/-- Preserve the literal source and result under the original release pattern and tests. -/
def rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:3"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted, env] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + 2 * v + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ] with v hQ
    real_defined [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted, env, hQ, hQ.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted, env] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 1, 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ] with v hQ
    complex_defined [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted, env, hQ, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsPrinted, env]

/-- Preserve the literal source and result under the original release pattern and tests. -/
def rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:8"
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 : ℝ) ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsPrinted, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + 2 * v + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ] with v hQ
    real_defined [r, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsPrinted, env, hQ, hQ.ne']
  · real_defined [r, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsPrinted, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 : ℂ) ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsPrinted, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 1, 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ] with v hQ
    complex_defined [r, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsPrinted, env, hQ, Complex.slitPlane_ne_zero hQ]
  · complex_defined [r, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsPrinted, env]

/-- Preserve the literal source and result under the original release pattern and tests. -/
def rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:26"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "b" then 3 else if s = "a" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 : ℝ) ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsPrinted, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 2 + 3 * v + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 2 + 3 * v + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hL : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v :=
      (show ContinuousAt (fun v : ℝ => 1 + v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ, hL] with v hQ hL
    real_defined [r, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsPrinted, env, hQ, hL, hQ.ne', hL.ne']
  · real_defined [r, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsPrinted, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "b" then 3 else if s = "a" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 : ℂ) ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsPrinted, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 1, 2 + 3 * v + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + 3 * v + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hL : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ, hL] with v hQ hL
    complex_defined [r, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsPrinted, env, hQ, hL, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hL]
  · complex_defined [r, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsPrinted, env]

/-- Preserve the literal source and result under the original release pattern and tests. -/
def rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:103"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "m" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReduction, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted, env] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReduction, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + v + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hL : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v :=
      (show ContinuousAt (fun v : ℝ => 1 + v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ, hL] with v hQ hL
    real_defined [r, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReduction, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted, env, hQ, hL, hQ.ne', hL.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReduction, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "m" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReduction, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted, env] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReduction, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 1, 1 + v + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hL : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ, hL] with v hQ hL
    complex_defined [r, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReduction, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted, env, hQ, hL, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hL]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReduction, rubi01_02_01_02Version4_16Rule103LinearPowerTimesQuadraticPowerReductionAsPrinted, env]

/-- Preserve the literal source and result under the original release pattern and tests. -/
def rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:104"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "m" then -1 else if s = "a" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, env] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 2 + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 2 + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hL : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v :=
      (show ContinuousAt (fun v : ℝ => 1 + v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ, hL] with v hQ hL
    real_defined [r, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, env, hQ, hL, hQ.ne', hL.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "m" then -1 else if s = "a" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, env] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 1, 2 + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hL : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ, hL] with v hQ hL
    complex_defined [r, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, env, hQ, hL, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hL]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule104LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, env]

/-- At `p = -1`, an aligned linear numerator has a logarithmic primitive.
The absolute value keeps the whole real domain of the original source. -/
def rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtMinusOne : CalculusRule :=
  { rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm.id ++ "AtMinusOne"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:8"
    result := .app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
      (.app1 .ln (.app1 .abs
        (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
          (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
      .eq (.var "p") (.int (-1)), .ne (.var "c") (.int 0)] }

/-- The real logarithmic branch has precisely the source's `Q ≠ 0` condition. -/
theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtMinusOne_holds_real :
    rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtMinusOne.HoldsForAllExponents .real := by
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOffAllCuts,
    CalculusRule.HoldsOffAllCutsWithHeads, CalculusRule.HoldsOffBranchCutsWithPowers,
    CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers,
    CalculusRule.awayFromBranchCuts, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtMinusOne, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm]
  intro env hc t hF
  real_defined [FieldInterpretation.real] at hc
  obtain ⟨hAlign, hp, hC⟩ := hc
  real_defined [FieldInterpretation.real] at hF ⊢
  rw [hp, (real_pow_two_and_pow_neg_one_and_pow_one _).2.1]
  refine ⟨⟨Or.inl hC, hF.mono fun _ hv => hv.elim (fun h => h.ne') And.left⟩, ?_⟩
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hQ := (hF.self_of_nhds).elim (fun h => h.ne') And.left
  have hD : HasDerivAt (fun v : ℝ => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
    convert (((hasDerivAt_id' t).const_mul b).const_add a).add (((hasDerivAt_id' t).pow 2).const_mul c) using 1
    ring
  have hLog := ((Real.hasDerivAt_log hQ).comp t hD).const_mul (e * (c⁻¹ * (1 / 2)))
  have hNum : d + e * t = e * (c⁻¹ * (1 / 2)) * (b + 2 * c * t) := by
    field_simp [hC]
    linear_combination hAlign
  rw [hNum]
  convert hLog using 1
  · rfl
  · ring

end OSR.Rubi
