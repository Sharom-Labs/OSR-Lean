module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
public import OSR.Toolkit.CenteredQuadraticPrimitive
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ConstantAffinePower
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The written affine–quadratic closed form on all its cases

When the written denominator vanishes, the affine factor is stationary,
its exponent vanishes, or its root is the center of the quadratic.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit OSR.Toolkit.CenteredPowerPrimitive Filter Topology

/-- Integrate the centered product without replacing either principal power. -/
def rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder : CalculusRule :=
  { rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder"
    shape := .antideriv
    integrals := []
    result := primitive
    conditions := cs }

theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder_holds_real :
    rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds InterpretationLaws.real)

theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder_holds_complex :
    rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds InterpretationLaws.complex)

/-- At zero affine order reduce to the remaining quadratic power. -/
def rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtZeroAffineOrder : CalculusRule :=
  { rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtZeroAffineOrder"
    shape := .antiderivRec
    integrals := [("I1", .pow quad p)]
    result := v "I1"
    conditions := [.eq m (z 0)] }

theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtZeroAffineOrder_holds_real :
    rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtZeroAffineOrder.HoldsForAllExponents .real := .of_off_all_cuts_real (drop_zero_order InterpretationLaws.real)

theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtZeroAffineOrder_holds_complex :
    rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtZeroAffineOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (drop_zero_order InterpretationLaws.complex)

/-- At zero slope, take the unchanged constant affine power outside the integral. -/
def rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower"
    shape := .antiderivRec
    result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
    integrals := [("I1", .pow quad (.var "p"))]
    conditions := [.eq (.var "e") (.int 0)] }

theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower_holds_real :
    rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower_holds_complex :
    rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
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
def rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)] }

/-- At zero slope the printed reciprocal has a zero denominator on a regular source chart. -/
theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [scale_real] with v hv
    real_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne']
  · real_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- At zero slope the printed reciprocal has a zero denominator on a regular source chart. -/
theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, Complex.cpow_natCast]
  · filter_upwards [scale_complex] with v hv
    complex_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · complex_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, Complex.cpow_natCast]

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update] $loc)

/-- Every written source point lies in one of the four charts. -/
theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten [] [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtZeroAffineOrder, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm] .real := by
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 2 else if s = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env] at ⊢
  · filter_upwards [scale_real] with u hl
    read_chart [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, hl, hl.ne'] at ⊢
  · intro E _ env t ht
    have hr := ht.1 rootTest (by simp [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rootTest])
    have ho := ht.1 (.eq (add (add m (mul (z 2) p)) (z 2)) (z 0)) (by simp [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten])
    read_chart [rootTest, Int.cast_neg] at hr ho
    have hov : env "m" + 2 * env "p" = -2 := by linear_combination ho
    have horder : env "m" + 2 * env "p" + 1 ≠ 0 := by rw [hov]; norm_num
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, he] at ⊢
    by_cases hm : env "m" = 0
    · refine ⟨rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtZeroAffineOrder, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtZeroAffineOrder, hm] at ⊢
    by_cases hc : env "b" * env "e" + -(2 * env "c" * env "d") = 0
    · refine ⟨rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder, cs, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢
    · refine ⟨rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, Int.cast_neg, hr, ho, he, hm, hc] at ⊢

/-- Every written source point lies in one of the four charts. -/
theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten [] [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtZeroAffineOrder, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm] .complex := by
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 2 else if s = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env] at ⊢
  · filter_upwards [scale_complex] with u hl
    read_chart [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, hl, Complex.slitPlane_ne_zero hl] at ⊢
  · intro E _ env t ht
    have hr := ht.1 rootTest (by simp [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rootTest])
    have ho := ht.1 (.eq (add (add m (mul (z 2) p)) (z 2)) (z 0)) (by simp [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten])
    read_chart [rootTest, Int.cast_neg] at hr ho
    have hov : env "m" + 2 * env "p" = -2 := by linear_combination ho
    have horder : env "m" + 2 * env "p" + 1 ≠ 0 := by rw [hov]; norm_num
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, he] at ⊢
    by_cases hm : env "m" = 0
    · refine ⟨rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtZeroAffineOrder, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtZeroAffineOrder, hm] at ⊢
    by_cases hc : env "b" * env "e" + -(2 * env "c" * env "d") = 0
    · refine ⟨rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder, cs, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢
    · refine ⟨rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, Int.cast_neg, hr, ho, he, hm, hc] at ⊢

end OSR.Rubi
