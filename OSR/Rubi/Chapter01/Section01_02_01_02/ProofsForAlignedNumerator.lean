module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.AlignedQuadraticNumerator
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # A linear numerator proportional to the quadratic derivative

Choose the proportionality factor from a nonzero coefficient. At order
minus one the residual is the logarithmic derivative, with no added cut.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit
  OSR.Toolkit.CenteredPowerPrimitive OSR.Toolkit.AffineQuadraticResonance OSR.Toolkit.AlignedQuadraticNumerator Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    assignmentWithIntegralValues])

/-- Preserve the literal source and result under the original release pattern and tests. -/
def rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm.id ++ "AsWritten"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:8"
    conditions := [alignment] }

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 : ℝ) ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + 2 * v + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ] with v hQ
    real_defined [r, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten, env, hQ, hQ.ne']
  · real_defined [r, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 : ℂ) ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 1, 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ] with v hQ
    complex_defined [r, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten, env, hQ, Complex.slitPlane_ne_zero hQ]
  · complex_defined [r, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten, env]

/-- At degree zero integrate the affine numerator and leave the constant power unchanged. -/
def rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtConstantQuadratic : CalculusRule :=
  { rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtConstantQuadratic"
    result := constantQuadraticPrimitive
    conditions := constantQuadraticTests }

/-- The degree-one logarithmic derivative is a residual with weight `d/b`. -/
def rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtAffineLogarithmicDerivative : CalculusRule :=
  { rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtAffineLogarithmicDerivative"
    result := mul affineWeight (v "I1")
    conditions := affineAtMinusOne
    shape := .antiderivRec
    integrals := [("I1", logarithmicDerivative)] }

/-- The degree-two logarithmic derivative is a residual with weight `e/(2c)`. -/
def rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtQuadraticLogarithmicDerivative : CalculusRule :=
  { rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtQuadraticLogarithmicDerivative"
    result := mul logWeight (v "I1")
    conditions := alignedAtMinusOne
    shape := .antiderivRec
    integrals := [("I1", logarithmicDerivative)] }

/-- Use the leading coefficient rather than dividing by the linear coefficient. -/
def rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormUsingQuadraticCoefficient : CalculusRule :=
  { rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormUsingQuadraticCoefficient"
    result := shiftedPrimitive
    conditions := alignedAtShiftableOrder }

theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtConstantQuadratic_holds_real :
    rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtConstantQuadratic.HoldsForAllExponents .real := .of_off_all_cuts_real (constant_quadratic InterpretationLaws.real)

theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtAffineLogarithmicDerivative_holds_real :
    rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtAffineLogarithmicDerivative.HoldsForAllExponents .real := .of_off_all_cuts_real (affine_log_derivative InterpretationLaws.real)

theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtQuadraticLogarithmicDerivative_holds_real :
    rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtQuadraticLogarithmicDerivative.HoldsForAllExponents .real := .of_off_all_cuts_real (aligned_log_derivative InterpretationLaws.real)

theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormUsingQuadraticCoefficient_holds_real :
    rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormUsingQuadraticCoefficient.HoldsForAllExponents .real := .of_off_all_cuts_real (aligned_shifted_primitive InterpretationLaws.real)

theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtConstantQuadratic_holds_complex :
    rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtConstantQuadratic.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (constant_quadratic InterpretationLaws.complex)

theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtAffineLogarithmicDerivative_holds_complex :
    rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtAffineLogarithmicDerivative.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (affine_log_derivative InterpretationLaws.complex)

theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtQuadraticLogarithmicDerivative_holds_complex :
    rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtQuadraticLogarithmicDerivative.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (aligned_log_derivative InterpretationLaws.complex)

theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormUsingQuadraticCoefficient_holds_complex :
    rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormUsingQuadraticCoefficient.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (aligned_shifted_primitive InterpretationLaws.complex)

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update] $loc)

/-- Cover each degree and exponent on the written alignment locus. -/
theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten [] [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtConstantQuadratic, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtAffineLogarithmicDerivative, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtQuadraticLogarithmicDerivative, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormUsingQuadraticCoefficient, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm] .real := by
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten, alignment, env] at ⊢
  · have hQ : ∀ᶠ u : ℝ in 𝓝 1, 0 < 1 + 2*u + u^2 :=
      (show ContinuousAt (fun u : ℝ => 1 + 2*u + u^2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hQ] with u hq
    read_chart [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, env, hq, hq.ne'] at ⊢
  · intro E _ env t ht
    have ha := ht.1 alignment (by simp [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten])
    have ha' := ha
    read_chart [alignment, Int.cast_neg] at ha'
    by_cases hc : env "c" = 0
    · by_cases hb : env "b" = 0
      · refine ⟨rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtConstantQuadratic, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtConstantQuadratic, constantQuadraticTests, hb, hc] at ⊢
      by_cases hp : env "p" = -1
      · have he : env "e" = 0 := by
          rcases mul_eq_zero.mp (show env "b" * env "e" = 0 by linear_combination -ha' + 2 * env "d" * hc) with h | h
          · exact (hb h).elim
          · exact h
        refine ⟨rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtAffineLogarithmicDerivative, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtAffineLogarithmicDerivative, affineAtMinusOne, Int.cast_neg, he, hc, hp, hb] at ⊢
      · have hp1 : env "p" + 1 ≠ 0 := by intro h; apply hp; linear_combination h
        refine ⟨rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, hb, hp1, Int.cast_neg, ha'] at ⊢
    by_cases hp : env "p" = -1
    · refine ⟨rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtQuadraticLogarithmicDerivative, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtQuadraticLogarithmicDerivative, alignedAtMinusOne, alignment, Int.cast_neg, ha', hc, hp] at ⊢
    · have hp1 : env "p" + 1 ≠ 0 := by intro h; apply hp; linear_combination h
      refine ⟨rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormUsingQuadraticCoefficient, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormUsingQuadraticCoefficient, alignedAtShiftableOrder, alignment, Int.cast_neg, ha', hc, hp1] at ⊢

/-- Cover each degree and exponent on the written alignment locus. -/
theorem rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten [] [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtConstantQuadratic, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtAffineLogarithmicDerivative, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtQuadraticLogarithmicDerivative, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormUsingQuadraticCoefficient, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm] .complex := by
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten, alignment, env] at ⊢
  · have hQ : ∀ᶠ u : ℂ in 𝓝 1, 1 + 2*u + u^2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun u : ℂ => 1 + 2*u + u^2) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ] with u hq
    read_chart [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, env, hq, Complex.slitPlane_ne_zero hq] at ⊢
  · intro E _ env t ht
    have ha := ht.1 alignment (by simp [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAsWritten])
    have ha' := ha
    read_chart [alignment, Int.cast_neg] at ha'
    by_cases hc : env "c" = 0
    · by_cases hb : env "b" = 0
      · refine ⟨rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtConstantQuadratic, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtConstantQuadratic, constantQuadraticTests, hb, hc] at ⊢
      by_cases hp : env "p" = -1
      · have he : env "e" = 0 := by
          rcases mul_eq_zero.mp (show env "b" * env "e" = 0 by linear_combination -ha' + 2 * env "d" * hc) with h | h
          · exact (hb h).elim
          · exact h
        refine ⟨rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtAffineLogarithmicDerivative, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtAffineLogarithmicDerivative, affineAtMinusOne, Int.cast_neg, he, hc, hp, hb] at ⊢
      · have hp1 : env "p" + 1 ≠ 0 := by intro h; apply hp; linear_combination h
        refine ⟨rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedForm, hb, hp1, Int.cast_neg, ha'] at ⊢
    by_cases hp : env "p" = -1
    · refine ⟨rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtQuadraticLogarithmicDerivative, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormAtQuadraticLogarithmicDerivative, alignedAtMinusOne, alignment, Int.cast_neg, ha', hc, hp] at ⊢
    · have hp1 : env "p" + 1 ≠ 0 := by intro h; apply hp; linear_combination h
      refine ⟨rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormUsingQuadraticCoefficient, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule008LinearTimesQuadraticPowerClosedFormUsingQuadraticCoefficient, alignedAtShiftableOrder, alignment, Int.cast_neg, ha', hc, hp1] at ⊢

end OSR.Rubi
