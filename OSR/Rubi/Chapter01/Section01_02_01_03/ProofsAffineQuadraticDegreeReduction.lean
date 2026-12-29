module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.AffineQuadraticDegree
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Degree reduction for two affine powers times a quadratic power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.AffineQuadraticDegree

/-- Differentiate `x` times the integrand. Subtracting the leading-degree contribution lowers
at least one exponent in each summand of the residual. -/
def rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree : CalculusRule where
  id := "integration.rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:90"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction.body
  result := result false
  integrals := [("I1", residual false)]
  independent := rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction.independent
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction.priority
  description := "RUBI 1.2.1.3 #90: reduction by degree without an integer test"
  provenance := rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction.provenance

theorem rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree_holds_real :
    rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.HoldsForAllExponents .real :=
  holds InterpretationLaws.real false

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else if k = "b" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree, rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree_holds_complex :
    rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  holds InterpretationLaws.complex false

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else if k = "b" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree, rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]


/-- Differentiate `x` times the integrand. Subtracting the leading-degree contribution lowers
at least one exponent in each summand of the residual. -/
def rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree : CalculusRule where
  id := "integration.rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:147"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.body
  result := result false
  integrals := [("I1", residual false)]
  independent := rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.independent
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.priority
  description := "RUBI 1.2.1.3 #147: reduction by degree without an integer test"
  provenance := rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.provenance

theorem rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree_holds_real :
    rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.HoldsForAllExponents .real :=
  holds InterpretationLaws.real false

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else if k = "b" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree, rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree_holds_complex :
    rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  holds InterpretationLaws.complex false

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else if k = "b" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree, rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

/-! ## Refutations at exponent minus one -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

local macro "complex_result_domain" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    assignmentWithIntegralValues])

/-- Preserve the literal source and result under the original release pattern and tests. -/
def rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:7"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0),
      .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "m" then -1 else if s = "b" then 2 else if s = "d" then 2 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, env] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + 2 * v + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hL : ∀ᶠ v : ℝ in 𝓝 1, 0 < 2 + v :=
      (show ContinuousAt (fun v : ℝ => 2 + v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ, hL] with v hQ hL
    real_defined [r, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, env, hQ, hL, hQ.ne', hL.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "m" then -1 else if s = "b" then 2 else if s = "d" then 2 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, env] at hi
    subst i; rfl
  · complex_result_domain [r, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 1, 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hL : ∀ᶠ v : ℂ in 𝓝 1, 2 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ, hL] with v hQ hL
    complex_result_domain [r, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, env, hQ, hL, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hL]
  · intro Φ
    complex_result_domain [r, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction, rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, env]

end

end OSR.Rubi
