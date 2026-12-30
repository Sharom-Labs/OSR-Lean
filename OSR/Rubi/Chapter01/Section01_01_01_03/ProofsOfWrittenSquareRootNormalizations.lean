module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedLocallyConstantFactor
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Undefined scales in the written affine normalizations

A normalized residual can be undefined even where all the source factors
are positive. The witnesses keep the selector tests of the release rule.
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

/-- The released normalization on its written parameter range. -/
def rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting with
    id := rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:41"
    offCutComplex := []
    conditions := [.or (.ge (.int 0) (.var "c")) (.ge (.int 0) (.var "e")),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }

/-- At `x = 2`, the source is regular but the residual integrand is undefined. -/
theorem rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted
  let env : String → ℝ := fun s => if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 2 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted, rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting, List.head!]) ?_
  · real_defined [r, rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted, rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real (-1) 2 (by norm_num [Complex.mem_slitPlane_iff]), affine_real 1 2 (by norm_num [Complex.mem_slitPlane_iff]), (show ∀ᶠ v : ℝ in 𝓝 2, 0 < v from lt_mem_nhds (by norm_num))] with v h0 h1 hx
    real_defined [r, rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted, rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, h0, h1, h0.ne', h1.ne', real_root_ne_zero h0, real_root_ne_zero h1, hx, real_root_ne_zero hx]
    linarith only [h0]
  · real_defined [r, rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted, rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!]

/-- The released normalization on its written parameter range. -/
def rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting with
    id := rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:45"
    offCutComplex := []
    conditions := [.or (.ge (.int 0) (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))) (.ge (.int 0) (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))),
      .ge (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }

/-- At `x = 0`, the source is regular but the residual integrand is undefined. -/
theorem rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted
  let env : String → ℝ := fun s => if s = "a" then 3 else if s = "e" then 3 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting, List.head!]) ?_
  · real_defined [r, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real 1 0 (by norm_num [Complex.mem_slitPlane_iff]), affine_real 3 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0 h1
    real_defined [r, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, h0, h1, h0.ne', h1.ne', real_root_ne_zero h0, real_root_ne_zero h1]
  · real_defined [r, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!]

/-- At `x = 0`, the source is regular but the residual integrand is undefined. -/
theorem rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted
  let env : String → ℂ := fun s => if s = "a" then 3 else if s = "e" then 3 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting, List.head!]) ?_
  · complex_defined [r, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting, env]
  · filter_upwards [affine_complex 1 0 (by norm_num [Complex.mem_slitPlane_iff]), affine_complex 3 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0 h1
    complex_defined [r, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting, env, h0, h1, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1]
  · complex_defined [r, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting, env, List.head!]

/-- The released normalization on its written parameter range. -/
def rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting with
    id := rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:48"
    offCutComplex := []
    conditions := [.or (.ge (.int 0) (.var "c")) (.ge (.int 0) (.var "e")),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At `x = 2`, the source is regular but the residual integrand is undefined. -/
theorem rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted
  let env : String → ℝ := fun s => if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 2 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting, List.head!]) ?_
  · real_defined [r, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real (-1) 2 (by norm_num [Complex.mem_slitPlane_iff]), affine_real 1 2 (by norm_num [Complex.mem_slitPlane_iff]), (show ∀ᶠ v : ℝ in 𝓝 2, 0 < v from lt_mem_nhds (by norm_num))] with v h0 h1 hx
    real_defined [r, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, h0, h1, h0.ne', h1.ne', real_root_ne_zero h0, real_root_ne_zero h1, hx, real_root_ne_zero hx]
    linarith only [h0]
  · real_defined [r, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!]

/-- The released normalization on its written parameter range. -/
def rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting with
    id := rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:53"
    offCutComplex := []
    conditions := [.ge (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At `x = 0`, the source is regular but the residual integrand is undefined. -/
theorem rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted
  let env : String → ℝ := fun s => 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting, List.head!]) ?_
  · real_defined [r, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real 1 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0
    real_defined [r, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, h0, h0.ne', real_root_ne_zero h0]
  · real_defined [r, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!]

/-- At `x = 0`, the source is regular but the residual integrand is undefined. -/
theorem rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted
  let env : String → ℂ := fun s => 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting, List.head!]) ?_
  · complex_defined [r, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting, env]
  · filter_upwards [affine_complex 1 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0
    complex_defined [r, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting, env, h0, Complex.slitPlane_ne_zero h0]
  · complex_defined [r, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting, env, List.head!]

/-- The released normalization on its written parameter range. -/
def rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting with
    id := rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:54"
    offCutComplex := []
    conditions := [.ge (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At `x = 0`, the source is regular but the residual integrand is undefined. -/
theorem rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted
  let env : String → ℝ := fun s => 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting, List.head!]) ?_
  · real_defined [r, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real 1 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0
    real_defined [r, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, h0, h0.ne', real_root_ne_zero h0]
  · real_defined [r, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!]

/-- At `x = 0`, the source is regular but the residual integrand is undefined. -/
theorem rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted
  let env : String → ℂ := fun s => 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting, List.head!]) ?_
  · complex_defined [r, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting, env]
  · filter_upwards [affine_complex 1 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0
    complex_defined [r, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting, env, h0, Complex.slitPlane_ne_zero h0]
  · complex_defined [r, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting, env, List.head!]

/-- The released normalization on its written parameter range. -/
def rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting with
    id := rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:36"
    offCutComplex := []
    conditions := [.ge (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At `x = 0`, the source is regular but the residual integrand is undefined. -/
theorem rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted
  let env : String → ℝ := fun s => if s = "e" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting, List.head!]) ?_
  · real_defined [r, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real 1 0 (by norm_num [Complex.mem_slitPlane_iff]), affine_real 2 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0 h1
    real_defined [r, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, h0, h1, h0.ne', h1.ne', real_root_ne_zero h0, real_root_ne_zero h1, real_pow_ne_zero _ h1]
  · real_defined [r, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!]

/-- At `x = 0`, the source is regular but the residual integrand is undefined. -/
theorem rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted
  let env : String → ℂ := fun s => if s = "e" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting, List.head!]) ?_
  · complex_defined [r, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting, env]
  · filter_upwards [affine_complex 1 0 (by norm_num [Complex.mem_slitPlane_iff]), affine_complex 2 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0 h1
    complex_defined [r, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting, env, h0, h1, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1]
  · complex_defined [r, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting, env, Complex.mem_slitPlane_iff, List.head!]

/-- The released normalization on its written parameter range. -/
def rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting with
    id := rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:38"
    offCutComplex := []
    conditions := [.ge (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At `x = 0`, the source is regular but the residual integrand is undefined. -/
theorem rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted
  let env : String → ℝ := fun s => if s = "e" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting, List.head!]) ?_
  · real_defined [r, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real 1 0 (by norm_num [Complex.mem_slitPlane_iff]), affine_real 2 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0 h1
    real_defined [r, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, h0, h1, h0.ne', h1.ne', real_root_ne_zero h0, real_root_ne_zero h1, real_pow_ne_zero _ h1]
  · real_defined [r, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!]

/-- At `x = 0`, the source is regular but the residual integrand is undefined. -/
theorem rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted
  let env : String → ℂ := fun s => if s = "e" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting, List.head!]) ?_
  · complex_defined [r, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting, env]
  · filter_upwards [affine_complex 1 0 (by norm_num [Complex.mem_slitPlane_iff]), affine_complex 2 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0 h1
    complex_defined [r, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting, env, h0, h1, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1]
  · complex_defined [r, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting, env, Complex.mem_slitPlane_iff, List.head!]

end OSR.Rubi
