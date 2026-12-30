module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
public import OSR.Toolkit.CenteredQuadraticPrimitive
public import OSR.Toolkit.VariantCoverage
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ConstantAffinePower
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The subunit affine order at a shared quadratic root

The written order bounds exclude resonance on the homogeneous chart.
The stationary, centered and noncentered charts exhaust the written source.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit OSR.Toolkit.CenteredPowerPrimitive Filter Topology

/-- Integrate the centered product without replacing either principal power. -/
def rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder : CalculusRule :=
  { rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder"
    shape := .antideriv
    integrals := []
    result := primitive
    conditions := cs }

theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder_holds_real :
    rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds InterpretationLaws.real)

theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder_holds_complex :
    rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds InterpretationLaws.complex)

/-- At zero slope, take the unchanged constant affine power outside the integral. -/
def rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower"
    result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
    integrals := [("I1", .pow quad (.var "p"))]
    conditions := [.eq (.var "e") (.int 0)] }

theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower_holds_real :
    rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower_holds_complex :
    rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  InterpretationLaws.complex.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

private theorem scale_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem scale_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

/-- The release selectors, without coefficient guards from shape matching. -/
def rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.int 0),
      .gt (.int 1) (.var "m"),
      .int (.app2 .mul (.int 2) (.var "p"))] }

/-- At zero slope the printed reciprocal has a zero denominator on a regular source chart. -/
theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 1 / 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [scale_real] with v hv
    real_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- At zero slope the printed reciprocal has a zero denominator on a regular source chart. -/
theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 1 / 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, Complex.cpow_natCast]
  · filter_upwards [scale_complex] with v hv
    complex_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, Complex.cpow_natCast]

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update] $loc)

/-- The stationary and centered charts complement the original reduction. -/
theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 1 / 2 else if s = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env] at ⊢
  · filter_upwards [scale_real] with u hl
    read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, hl, hl.ne'] at ⊢
  · intro E _ env t ht
    have hr := ht.1 rootTest (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rootTest])
    have hp := ht.1 (.gt (z (-1)) p) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hm := ht.1 (.gt (z 1) m) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hm₀ := ht.1 (.gt m (z 0)) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hi := ht.1 (.int (mul (z 2) p)) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    read_chart [rootTest, Int.cast_neg] at hr hp hm hm₀ hi
    have hp1 : env "p" + 1 ≠ 0 := by intro h; linarith
    have horder : env "m" + 2 * env "p" + 1 ≠ 0 := by intro h; linarith
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, he] at ⊢
    by_cases hc : env "b" * env "e" + -(2 * env "c" * env "d") = 0
    · refine ⟨rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, cs, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢
    · refine ⟨rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, Int.cast_neg, hr, hp, hm, hm₀, hi, he, hc, hp1] at ⊢

/-- The stationary and centered charts complement the original reduction. -/
theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 1 / 2 else if s = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env] at ⊢
  · filter_upwards [scale_complex] with u hl
    read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, hl, Complex.slitPlane_ne_zero hl] at ⊢
  · intro E _ env t ht
    have hr := ht.1 rootTest (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rootTest])
    have hp := ht.1 (.gt (z (-1)) p) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hm := ht.1 (.gt (z 1) m) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hm₀ := ht.1 (.gt m (z 0)) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hi := ht.1 (.int (mul (z 2) p)) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    read_chart [rootTest, Int.cast_neg] at hr hp hm hm₀ hi
    have hp1 : env "p" + 1 ≠ 0 := by
      intro hh
      have hh' := congrArg Complex.re hh
      norm_num at hh'
      linarith [hp.1]
    have horder : env "m" + 2 * env "p" + 1 ≠ 0 := by
      intro hh
      have hh' := congrArg Complex.re hh
      norm_num [Complex.mul_re] at hh'
      linarith [hp.1, hm.1]
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, he] at ⊢
    by_cases hc : env "b" * env "e" + -(2 * env "c" * env "d") = 0
    · refine ⟨rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, cs, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢
    · refine ⟨rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, Int.cast_neg, hr, hp, hm, hm₀, hi, he, hc, hp1] at ⊢

end OSR.Rubi
