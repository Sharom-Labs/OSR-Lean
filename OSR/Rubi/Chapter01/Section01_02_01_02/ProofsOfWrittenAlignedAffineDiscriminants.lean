module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
import OSR.FractionalPower.RealCounterexample
public import OSR.Toolkit.CenteredAffineQuadraticWithResultant
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Written aligned-affine rules at a double quadratic root

At the sample quadratic `1 + 2 x + x²`, the integrand is regular near `0`.
Take the aligned affine `1+x`. The written result divides by the
vanishing quadratic discriminant; both source factors are nonzero near `0`.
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

namespace AlignedAffineQuadraticSelectors

open OSR.Toolkit.AffineQuadraticReciprocals (v i add mul)
abbrev z := i
abbrev m := v "m"
abbrev p := v "p"
abbrev e := v "e"
abbrev d := v "d"
abbrev writtenOrder := add (add m (mul (z 2) p)) (z 3)
abbrev alignedTest : Condition := OSR.Toolkit.CenteredAffineQuadraticWithResultant.aligned
abbrev halfOrder : Expr := .pow (z 2) (z (-1))
abbrev halfIntegral := Condition.int (mul (z 2) p)
abbrev resonanceIntegral := Condition.int (mul writtenOrder halfOrder)

end AlignedAffineQuadraticSelectors

open AlignedAffineQuadraticSelectors
open OSR.Toolkit.AffineQuadraticReciprocals (add mul)

/-- Keep the original result and integrand and restore the written selectors. -/
def rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted : CalculusRule :=
  { rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion with
    id := rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:9"
    conditions := [alignedTest] }

/-- The written reciprocal of the discriminant has no value on a regular real source. -/
theorem rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion, env, alignedTest, CenteredAffineQuadraticWithResultant.aligned,
      CenteredAffineQuadraticWithResultant.z, CenteredAffineQuadraticWithResultant.b,
      CenteredAffineQuadraticWithResultant.c, CenteredAffineQuadraticWithResultant.d,
      CenteredAffineQuadraticWithResultant.e, AffineQuadraticReciprocals.v, writtenOrder, halfOrder, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, scale_real] with v hv hl
    have hD := mul_ne_zero hl.ne' hv.ne'
    real_defined [r, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion, env, hv, hl, hv.ne', hl.ne', hD]
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion, env, PowerExtension.real, List.head!]

/-- The written reciprocal of the discriminant has no value on a regular complex source. -/
theorem rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion, env, alignedTest, CenteredAffineQuadraticWithResultant.aligned,
      CenteredAffineQuadraticWithResultant.z, CenteredAffineQuadraticWithResultant.b,
      CenteredAffineQuadraticWithResultant.c, CenteredAffineQuadraticWithResultant.d,
      CenteredAffineQuadraticWithResultant.e, AffineQuadraticReciprocals.v, writtenOrder, halfOrder]
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    have hD := mul_ne_zero hln hn
    complex_defined [r, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion, env, hv, hl, hn, hln, hD]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion, env]

/-- Keep the original result and integrand and restore the written selectors. -/
def rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:21"
    conditions := [alignedTest, .ne writtenOrder (z 0), .gt (z (-1)) m,
      .or halfIntegral (.or (.int m) resonanceIntegral),
      .or halfIntegral (.or (.rat p) resonanceIntegral)] }

/-- The written reciprocal of the discriminant has no value on a regular real source. -/
theorem rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "m" then -2 else if s = "p" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction, env, alignedTest, CenteredAffineQuadraticWithResultant.aligned,
      CenteredAffineQuadraticWithResultant.z, CenteredAffineQuadraticWithResultant.b,
      CenteredAffineQuadraticWithResultant.c, CenteredAffineQuadraticWithResultant.d,
      CenteredAffineQuadraticWithResultant.e, AffineQuadraticReciprocals.v, writtenOrder, halfOrder, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, scale_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction, env, hv, hl, hv.ne', hl.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction, env, PowerExtension.real, List.head!]

/-- The written reciprocal of the discriminant has no value on a regular complex source. -/
theorem rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "m" then -2 else if s = "p" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction, env, alignedTest, CenteredAffineQuadraticWithResultant.aligned,
      CenteredAffineQuadraticWithResultant.z, CenteredAffineQuadraticWithResultant.b,
      CenteredAffineQuadraticWithResultant.c, CenteredAffineQuadraticWithResultant.d,
      CenteredAffineQuadraticWithResultant.e, AffineQuadraticReciprocals.v, writtenOrder, halfOrder]
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    complex_defined [r, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction, env, hv, hl, hn, hln]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction, env]

end OSR.Rubi
