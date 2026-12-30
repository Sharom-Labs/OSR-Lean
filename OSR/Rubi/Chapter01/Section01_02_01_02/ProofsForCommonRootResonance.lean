module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
public import OSR.Toolkit.AffineQuadraticResonance
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ConstantAffinePower
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # A shared affine root at quadratic order minus one

The common-root equality factors `e²Q` exactly. At the singular order this
cancels the affine numerator without splitting any principal powers.
When the degree drops, the two affine powers have a locally constant product.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit
  OSR.Toolkit.CenteredPowerPrimitive OSR.Toolkit.AffineQuadraticResonance Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    assignmentWithIntegralValues])

/-- Preserve the literal source and result under the original release pattern and tests. -/
def rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm.id ++ "AsWritten"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:26"
    conditions := [rootTest, .eq (add m p) (z 0)] }

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "b" then 3 else if s = "a" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 : ℝ) ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 2 + 3 * v + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 2 + 3 * v + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hL : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v :=
      (show ContinuousAt (fun v : ℝ => 1 + v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ, hL] with v hQ hL
    real_defined [r, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten, env, hQ, hL, hQ.ne', hL.ne']
  · real_defined [r, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "b" then 3 else if s = "a" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 : ℂ) ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 1, 2 + 3 * v + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + 3 * v + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hL : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ, hL] with v hQ hL
    complex_defined [r, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten, env, hQ, hL, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hL]
  · complex_defined [r, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten, env]

/-- At zero slope the unchanged affine power is constant. -/
def rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower"
    shape := .antiderivRec
    result := mul (.pow d m) (v "I1")
    integrals := [("I1", .pow quad p)]
    conditions := [.eq e (z 0)] }

/-- Cancel the affine root and integrate the reciprocal of the other factor. -/
def rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtMinusOneByCommonRootCancellation : CalculusRule :=
  { rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtMinusOneByCommonRootCancellation"
    shape := .antiderivRec
    result := mul squaredSlope (v "I1")
    integrals := [("I1", .pow secondFactor (z (-1)))]
    conditions := rootReciprocalTests }

/-- A proportional pair at opposite orders is constant on each source chart. -/
def rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtProportionalLinearPowers : CalculusRule :=
  { rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtProportionalLinearPowers"
    result := mul x body
    conditions := proportionalTests }

theorem rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower_holds_real :
    rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (InterpretationLaws.real.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide))

theorem rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtMinusOneByCommonRootCancellation_holds_real :
    rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtMinusOneByCommonRootCancellation.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (cancel_common_root InterpretationLaws.real)

theorem rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtProportionalLinearPowers_holds_real :
    rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtProportionalLinearPowers.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (opposite_orders_at_degree_drop InterpretationLaws.real)

theorem rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower_holds_complex :
    rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (InterpretationLaws.complex.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide))

theorem rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtMinusOneByCommonRootCancellation_holds_complex :
    rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtMinusOneByCommonRootCancellation.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (cancel_common_root InterpretationLaws.complex)

theorem rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtProportionalLinearPowers_holds_complex :
    rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtProportionalLinearPowers.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (opposite_orders_at_degree_drop InterpretationLaws.complex)

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update] $loc)

/-- The stationary, degree-drop, resonant and ordinary charts exhaust the literal tests. -/
theorem rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten [] [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtProportionalLinearPowers, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtMinusOneByCommonRootCancellation, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm] .real := by
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "b" then 3 else if s = "a" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten, rootTest, env] at ⊢
  · have hQ : ∀ᶠ u : ℝ in 𝓝 1, 0 < 2 + 3 * u + u ^ 2 :=
      (show ContinuousAt (fun u : ℝ => 2 + 3*u + u^2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    have hA : ∀ᶠ u : ℝ in 𝓝 1, 0 < 1 + u :=
      (show ContinuousAt (fun u : ℝ => 1 + u) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hQ, hA] with u hq ha
    read_chart [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, env, hq, ha, hq.ne', ha.ne'] at ⊢
  · intro E _ env t ht
    have hr := ht.1 rootTest (by simp [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten])
    have ho := ht.1 (.eq (add m p) (z 0)) (by simp [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten])
    read_chart [rootTest, Int.cast_neg] at hr ho
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, he] at ⊢
    by_cases hc : env "c" = 0
    · refine ⟨rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtProportionalLinearPowers, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtProportionalLinearPowers, proportionalTests, rootTest, Int.cast_neg, hr, ho, he, hc] at ⊢
      simpa [hc] using hr
    by_cases hp : env "p" = -1
    · have hm : env "m" = 1 := by linear_combination ho - hp
      refine ⟨rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtMinusOneByCommonRootCancellation, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtMinusOneByCommonRootCancellation, rootReciprocalTests, rootTest, Int.cast_neg, hr, he, hm, hp] at ⊢
    · have hp1 : env "p" + 1 ≠ 0 := by intro h; apply hp; linear_combination h
      refine ⟨rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, Int.cast_neg, hr, ho, he, hc, hp1] at ⊢

/-- The stationary, degree-drop, resonant and ordinary charts exhaust the literal tests. -/
theorem rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten [] [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtProportionalLinearPowers, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtMinusOneByCommonRootCancellation, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm] .complex := by
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "b" then 3 else if s = "a" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten, rootTest, env] at ⊢
  · have hQ : ∀ᶠ u : ℂ in 𝓝 1, 2 + 3 * u + u ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun u : ℂ => 2 + 3*u + u^2) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hA : ∀ᶠ u : ℂ in 𝓝 1, 1 + u ∈ Complex.slitPlane :=
      (show ContinuousAt (fun u : ℂ => 1 + u) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ, hA] with u hq ha
    read_chart [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, env, hq, ha, Complex.slitPlane_ne_zero hq, Complex.slitPlane_ne_zero ha] at ⊢
  · intro E _ env t ht
    have hr := ht.1 rootTest (by simp [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten])
    have ho := ht.1 (.eq (add m p) (z 0)) (by simp [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAsWritten])
    read_chart [rootTest, Int.cast_neg] at hr ho
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, he] at ⊢
    by_cases hc : env "c" = 0
    · refine ⟨rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtProportionalLinearPowers, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtProportionalLinearPowers, proportionalTests, rootTest, Int.cast_neg, hr, ho, he, hc] at ⊢
      simpa [hc] using hr
    by_cases hp : env "p" = -1
    · have hm : env "m" = 1 := by linear_combination ho - hp
      refine ⟨rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtMinusOneByCommonRootCancellation, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedFormAtMinusOneByCommonRootCancellation, rootReciprocalTests, rootTest, Int.cast_neg, hr, he, hm, hp] at ⊢
    · have hp1 : env "p" + 1 ≠ 0 := by intro h; apply hp; linear_combination h
      refine ⟨rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule026LinearPowerTimesQuadraticPowerClosedForm, Int.cast_neg, hr, ho, he, hc, hp1] at ⊢

end OSR.Rubi
