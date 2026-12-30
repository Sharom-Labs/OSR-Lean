module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.CenteredQuadraticPrimitive
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsAtCenteredNonresonantOrders
import OSR.Toolkit.AffineQuadraticResonance
import OSR.Toolkit.ConstantAffinePower
import OSR.Toolkit.RepeatedRootQuadraticPrimitive
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # An odd affine power at a repeated quadratic root

The written tests imply the homogeneous relation unless the quadratic is
constant. Keep both original powers to integrate the nonresonant product
or, at resonance, use a logarithm on the relevant chart.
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

/-- Keep the literal release selectors, without adding degree or order exclusions. -/
def rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int (0)), .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.int (2)) (.int (-1))))] }

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 : ℝ) ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + 2 * v + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hL : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v :=
      (show ContinuousAt (fun v : ℝ => 1 + v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ, hL] with v hQ hL
    real_defined [r, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, env, hQ, hL, hQ.ne', hL.ne']
  · real_defined [r, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 : ℂ) ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 1, 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hL : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ, hL] with v hQ hL
    complex_defined [r, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, env, hQ, hL, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hL]
  · complex_defined [r, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, env]

/-- Extract the constant quadratic power without rewriting the affine power. -/
def rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantQuadratic : CalculusRule :=
  { rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantQuadratic"
    shape := .antiderivRec
    result := mul (.pow a p) (v "I1")
    integrals := [("I1", .pow affine m)]
    conditions := [.eq b (z 0), .eq c (z 0)] }

/-- Extract the constant affine power without rewriting the quadratic power. -/
def rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower"
    shape := .antiderivRec
    integrals := [("I1", .pow quad p)]
    result := mul (.pow d m) (v "I1")
    conditions := [.eq e (z 0)] }

/-- Use the homogeneous primitive away from resonance. -/
def rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder : CalculusRule :=
  { rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder"
    result := primitive
    conditions := cs }

/-- At resonance use the real logarithm of the absolute affine factor. -/
def rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonantOrder : CalculusRule :=
  { rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonantOrder"
    result := realPrimitive
    conditions := logConditions }

/-- At resonance use the complex logarithm of the affine factor. -/
def rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnPositiveLogChart : CalculusRule :=
  { rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnPositiveLogChart"
    offCutComplex := [affine]
    result := mul logCoefficient (.app1 .ln affine)
    conditions := logConditions }

/-- At resonance use the complex logarithm of the negative affine factor. -/
def rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnNegativeLogChart : CalculusRule :=
  { rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnNegativeLogChart"
    offCutComplex := [mul (z (-1)) affine]
    result := mul logCoefficient (.app1 .ln (mul (z (-1)) affine))
    conditions := logConditions }

theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantQuadratic_holds_real :
    rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantQuadratic.HoldsForAllExponents .real := .of_off_all_cuts_real (OSR.Toolkit.RepeatedRootPrimitive.at_constant_quadratic InterpretationLaws.real)

theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower_holds_real :
    rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower.HoldsForAllExponents .real := .of_off_all_cuts_real (InterpretationLaws.real.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide))

theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder_holds_real :
    rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder.HoldsForAllExponents .real := .of_off_all_cuts_real (holds InterpretationLaws.real)

theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonantOrder_holds_real :
    rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonantOrder.HoldsForAllExponents .real := .of_off_all_cuts_real (holds_real_log)

theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantQuadratic_holds_complex :
    rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantQuadratic.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (OSR.Toolkit.RepeatedRootPrimitive.at_constant_quadratic InterpretationLaws.complex)

theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower_holds_complex :
    rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (InterpretationLaws.complex.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide))

theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder_holds_complex :
    rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (holds InterpretationLaws.complex)

def rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnPositiveLogChart.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnPositiveLogChart_holds_complex :
    rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnPositiveLogChart.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnPositiveLogChart.heads .complex :=
  rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart_holds_complex

def rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnNegativeLogChart.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnNegativeLogChart_holds_complex :
    rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnNegativeLogChart.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnNegativeLogChart.heads .complex :=
  rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart_holds_complex

private abbrev discriminantTest : Condition := .eq discriminant (z 0)
private abbrev alignmentTerm : Expr := add (mul timesTwoC d) (mul (mul (z (-1)) b) e)

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update] $loc)

/-- Split the written repeated-root and alignment locus by degree and order. -/
theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten [] [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantQuadratic, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonantOrder] .real := by
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, env] at ⊢
  · have hL : ∀ᶠ u : ℝ in 𝓝 1, 0 < 1 + u :=
      (show ContinuousAt (fun u : ℝ => 1 + u) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    have hQ : ∀ᶠ u : ℝ in 𝓝 1, 0 < 1 + 2*u + u^2 :=
      (show ContinuousAt (fun u : ℝ => 1 + 2*u + u^2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hL, hQ] with u hl hq
    read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm, env, hl, hq, hl.ne', hq.ne'] at ⊢
  · intro EI _ env t ht
    have hg := ht.1 discriminantTest (by simp [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, discriminantTest, discriminant])
    have ha := ht.1 (.eq alignmentTerm (z 0)) (by simp [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, alignmentTerm])
    read_chart [discriminantTest, discriminant, alignmentTerm, Int.cast_neg] at hg ha
    by_cases hc₀ : env "c" = 0
    · have hb : env "b" = 0 := by by_contra h; exact pow_ne_zero 2 h (by simpa [hc₀] using hg)
      refine ⟨rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantQuadratic, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantQuadratic, hb, hc₀] at ⊢
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, he] at ⊢
    have hc : env "b" * env "e" + -(2 * env "c" * env "d") = 0 := by linear_combination -ha
    have hr : env "c" * env "d"^2 + -(env "b" * env "d" * env "e") + env "a" * env "e"^2 = 0 := by
      apply mul_left_cancel₀ (show 4 * env "c" ≠ 0 from mul_ne_zero (by norm_num) hc₀)
      linear_combination (2 * env "c" * env "d" - env "b" * env "e") * ha - env "e"^2 * hg
    by_cases horder : env "m" + 2 * env "p" + 1 = 0
    · refine ⟨rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonantOrder, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonantOrder, logConditions, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢
    · refine ⟨rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder, cs, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢

/-- Split the written repeated-root and alignment locus by degree and order. -/
theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten [] [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantQuadratic, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnPositiveLogChart, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnNegativeLogChart] .complex := by
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, env] at ⊢
  · have hL : ∀ᶠ u : ℂ in 𝓝 1, 1 + u ∈ Complex.slitPlane :=
      (show ContinuousAt (fun u : ℂ => 1 + u) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hQ : ∀ᶠ u : ℂ in 𝓝 1, 1 + 2*u + u^2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun u : ℂ => 1 + 2*u + u^2) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hL, hQ] with u hl hq
    read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm, env, hl, hq, Complex.slitPlane_ne_zero hl, Complex.slitPlane_ne_zero hq] at ⊢
  · intro EI _ env t ht
    have hg := ht.1 discriminantTest (by simp [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, discriminantTest, discriminant])
    have ha := ht.1 (.eq alignmentTerm (z 0)) (by simp [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, alignmentTerm])
    read_chart [discriminantTest, discriminant, alignmentTerm, Int.cast_neg] at hg ha
    by_cases hc₀ : env "c" = 0
    · have hb : env "b" = 0 := by by_contra h; exact pow_ne_zero 2 h (by simpa [hc₀] using hg)
      refine ⟨rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantQuadratic, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantQuadratic, hb, hc₀] at ⊢
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower, he] at ⊢
    have hc : env "b" * env "e" + -(2 * env "c" * env "d") = 0 := by linear_combination -ha
    have hr : env "c" * env "d"^2 + -(env "b" * env "d" * env "e") + env "a" * env "e"^2 = 0 := by
      apply mul_left_cancel₀ (show 4 * env "c" ≠ 0 from mul_ne_zero (by norm_num) hc₀)
      linear_combination (2 * env "c" * env "d" - env "b" * env "e") * ha - env "e"^2 * hg
    by_cases horder : env "m" + 2 * env "p" + 1 = 0
    · have hBase : env "d" + env "e" * t ≠ 0 := by
        intro hz
        have hu := ht.2.self_of_nhds
        read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm, hz, Complex.mem_slitPlane_iff] at hu
      have hcont : ContinuousAt (fun u : ℂ => env "d" + env "e" * u) t := by fun_prop
      by_cases hslit : env "d" + env "e" * t ∈ Complex.slitPlane
      · refine ⟨rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnPositiveLogChart, by simp, ?_, ?_⟩
        · read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnPositiveLogChart, logConditions, rootTest, aligned, order,
            Int.cast_neg, hr, hc, he, horder] at ⊢
        · have hloc := hcont.eventually (Complex.isOpen_slitPlane.mem_nhds hslit)
          filter_upwards [ht.2, hloc] with u hu hs
          read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm] at hu
          read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnPositiveLogChart,
            rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm, undefinedOnBranchCutsOf,
            undefinedAtZerosOf, Int.cast_neg, hs, Complex.slitPlane_ne_zero hs] at ⊢
          exact ⟨⟨Or.inl hs, hu.2⟩, Or.inr (Or.inl hs)⟩
      · have hslit' : -(env "d" + env "e" * t) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff] at hslit ⊢
          push Not at hslit
          have hRe : (env "d" + env "e" * t).re ≠ 0 := fun h => hBase (Complex.ext h hslit.2)
          exact Or.inl (by simpa only [Complex.neg_re, neg_pos] using lt_of_le_of_ne hslit.1 hRe)
        refine ⟨rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnNegativeLogChart, by simp, ?_, ?_⟩
        · read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnNegativeLogChart, logConditions, rootTest, aligned, order,
            Int.cast_neg, hr, hc, he, horder] at ⊢
        · have hloc := hcont.neg.eventually (Complex.isOpen_slitPlane.mem_nhds hslit')
          filter_upwards [ht.2, hloc] with u hu hs
          read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm] at hu
          read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredResonanceOnNegativeLogChart,
            rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedForm, undefinedOnBranchCutsOf,
            undefinedAtZerosOf, Int.cast_neg, hs, Complex.slitPlane_ne_zero hs] at ⊢
          exact ⟨hu, Or.inr (Or.inl (by change -(env "d" + env "e" * u) ∈ Complex.slitPlane at hs; simpa only [neg_add_rev] using hs))⟩
    · refine ⟨rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder, cs, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢

end OSR.Rubi
