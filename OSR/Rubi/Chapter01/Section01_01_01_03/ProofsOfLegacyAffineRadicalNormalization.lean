module

public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsOfAffineRadicalsBySlopeMagnitude
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Undefined scales in the written affine normalizations

A normalized residual can be undefined even where all the source factors
are positive. These are the original 4.16 formulas; the replacements use slope magnitudes.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    complex_sqrt_one, complex_sqrt_eq_zero, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem affine_real (c t : ℝ) (h : 0 < c + t) :
    ∀ᶠ v in 𝓝 t, 0 < c + v :=
  (show ContinuousAt (fun v : ℝ => c + v) t by fun_prop).eventually (lt_mem_nhds h)

private theorem affine_complex (c t : ℂ) (h : c + t ∈ Complex.slitPlane) :
    ∀ᶠ v in 𝓝 t, c + v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => c + v) t by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds h)

/-- The v4.16 normalization with its written numerical selectors. -/
def rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting with
    id := rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:33"
    offCutReal := []
    offCutComplex := []
    conditions := [.ge (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At e = 2, all other coefficients 1, and x = 0, the source is regular but the residual takes the square root of −(1+x). -/
theorem rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted_not_holds_real

/-- At e = 2, all other coefficients 1, and x = 0, the source is regular but the residual takes the square root of −(1+x). -/
theorem rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted_not_holds_complex

/-- Normalize the affine radicals with positive scales without restricting the source chart. -/
def rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted with
    id := rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.id ++ "AsPrintedBySlopeMagnitude"
    result := rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude.result
    integrals := rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude.integrals
    conditions := rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude.conditions }

theorem rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real

theorem rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex

/-- The v4.16 normalization with its written numerical selectors. -/
def rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting with
    id := rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:35"
    offCutReal := []
    offCutComplex := []
    conditions := [.ge (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At e = 2, all other coefficients 1, and x = 0, the source is regular but the residual takes the square root of −(1+x). -/
theorem rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted_not_holds_real

/-- At e = 2, all other coefficients 1, and x = 0, the source is regular but the residual takes the square root of −(1+x). -/
theorem rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted_not_holds_complex

/-- Normalize the affine radicals with positive scales without restricting the source chart. -/
def rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted with
    id := rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.id ++ "AsPrintedBySlopeMagnitude"
    result := rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude.result
    integrals := rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude.integrals
    conditions := rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude.conditions }

theorem rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude_holds_real

theorem rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude_holds_complex

/-- The v4.16 normalization with its written numerical selectors. -/
def rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting with
    id := rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:38"
    offCutReal := []
    offCutComplex := []
    conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
      .or (.ge (.int 0) (.var "c")) (.ge (.int 0) (.var "e")),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }

/-- At c = −1, all other coefficients 1, and x = 2, the source is regular but the residual takes the square root of 1−x. The extra written selector d e − c f ≠ 0 holds (the value is 2). -/
theorem rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted
  let env : String → ℝ := fun s => if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 2 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted, rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting, List.head!]) ?_
  · real_defined [r, rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted, rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real (-1) 2 (by norm_num [Complex.mem_slitPlane_iff]), affine_real 1 2 (by norm_num [Complex.mem_slitPlane_iff]), (show ∀ᶠ v : ℝ in 𝓝 2, 0 < v from lt_mem_nhds (by norm_num))] with v h0 h1 hx
    real_defined [r, rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted, rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, h0, h1, h0.ne', h1.ne', real_root_ne_zero h0, real_root_ne_zero h1, hx, real_root_ne_zero hx]
    linarith only [h0]
  · real_defined [r, rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted, rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!]

/-- Normalize the affine radicals with positive scales without restricting the source chart. -/
def rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted with
    id := rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.id ++ "AsPrintedBySlopeMagnitude"
    result := rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude.result
    integrals := rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude.integrals
    conditions := rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude.conditions }

theorem rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude_holds_real

theorem rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude_holds_complex

/-- The v4.16 normalization with its written numerical selectors. -/
def rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting with
    id := rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:40"
    offCutReal := []
    offCutComplex := []
    conditions := [.or (.ge (.int 0) (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))) (.ge (.int 0) (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))),
      .ge (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }

/-- At a = e = 3, all other coefficients 1, and x = 0, the source is regular while the residual divides by b e − a f = 0. -/
theorem rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted_not_holds_real

/-- At a = e = 3, all other coefficients 1, and x = 0, the source is regular while the residual divides by b e − a f = 0. -/
theorem rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted_not_holds_complex

/-- Normalize the affine radicals with positive scales without restricting the source chart. -/
def rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted with
    id := rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.id ++ "AsPrintedBySlopeMagnitude"
    result := rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.result
    integrals := rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.integrals
    conditions := rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.conditions }

theorem rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real

theorem rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex

/-- The v4.16 normalization with its written numerical selectors. -/
def rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting with
    id := rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:43"
    offCutReal := []
    offCutComplex := []
    conditions := [.or (.ge (.int 0) (.var "c")) (.ge (.int 0) (.var "e")),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At c = −1, all other coefficients 1, and x = 2, the source is regular but the residual takes the square root of 1−x. -/
theorem rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted_not_holds_real

/-- Normalize the affine radicals with positive scales without restricting the source chart. -/
def rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted with
    id := rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.id ++ "AsPrintedBySlopeMagnitude"
    result := rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.result
    integrals := rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.integrals
    conditions := rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.conditions }

theorem rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real

theorem rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex

/-- The v4.16 normalization with its written numerical selectors. -/
def rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting with
    id := rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:47"
    offCutReal := []
    offCutComplex := []
    conditions := [.ge (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- With every coefficient 1 and x = 0, the source is regular while the residual divides by b c − a d = 0. -/
theorem rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted_not_holds_real

/-- With every coefficient 1 and x = 0, the source is regular while the residual divides by b c − a d = 0. -/
theorem rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted_not_holds_complex

/-- Normalize the affine radicals with positive scales without restricting the source chart. -/
def rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewritingAsPrinted with
    id := rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting.id ++ "AsPrintedBySlopeMagnitude"
    result := rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.result
    integrals := rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.integrals
    conditions := rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.conditions }

theorem rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real

theorem rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex

/-- The v4.16 normalization with its written numerical selectors. -/
def rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting with
    id := rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:48"
    offCutReal := []
    offCutComplex := []
    conditions := [.ge (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- With every coefficient 1 and x = 0, the source is regular while the residual divides by b e − a f = 0. -/
theorem rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted_not_holds_real

/-- With every coefficient 1 and x = 0, the source is regular while the residual divides by b e − a f = 0. -/
theorem rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted_not_holds_complex

/-- Normalize the affine radicals with positive scales without restricting the source chart. -/
def rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewritingAsPrinted with
    id := rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting.id ++ "AsPrintedBySlopeMagnitude"
    result := rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.result
    integrals := rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.integrals
    conditions := rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.conditions }

theorem rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real

theorem rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex

end OSR.Rubi
