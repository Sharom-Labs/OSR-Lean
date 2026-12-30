module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.AffineQuadraticResonance
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # A linear numerator at a repeated quadratic root

At the singular exponent, only a logarithmic derivative remains after a
rational boundary term. When the quadratic becomes constant the source
has the elementary affine primitive.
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
def rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction.id ++ "AsWritten"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:3"
    conditions := [.eq discriminant (z 0)] }

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten, env] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + 2 * v + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ] with v hQ
    real_defined [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten, env, hQ, hQ.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten, env] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 1, 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ] with v hQ
    complex_defined [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten, env, hQ, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten, env]

/-- When `b=c=0`, integrate the affine numerator with the constant power unchanged. -/
def rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtConstantQuadratic : CalculusRule :=
  { rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtConstantQuadratic"
    shape := .antideriv
    integrals := []
    result := constantQuadraticPrimitive
    conditions := constantQuadraticTests }

/-- Use the real logarithm of the absolute quadratic, with the rational term. -/
def rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtRepeatedRootLogarithm : CalculusRule :=
  { rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtRepeatedRootLogarithm"
    shape := .antideriv
    integrals := []
    result := repeatedReciprocalPrimitive (.app1 .ln (.app1 .abs quad))
    conditions := repeatedReciprocalTests }

/-- Keep the logarithmic derivative as a residual rather than adding a complex cut. -/
def rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtMinusOneWithLogarithmicDerivative : CalculusRule :=
  { rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtMinusOneWithLogarithmicDerivative"
    result := add repeatedRationalPart (mul logWeight (v "I1"))
    integrals := [("I1", logarithmicDerivative)]
    conditions := repeatedReciprocalTests }

theorem rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtRepeatedRootLogarithm_holds_real :
    rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtRepeatedRootLogarithm.HoldsForAllExponents .real := .of_off_all_cuts_real repeated_at_minus_one_real

theorem rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtConstantQuadratic_holds_real :
    rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtConstantQuadratic.HoldsForAllExponents .real := .of_off_all_cuts_real (constant_quadratic InterpretationLaws.real)

theorem rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtMinusOneWithLogarithmicDerivative_holds_real :
    rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtMinusOneWithLogarithmicDerivative.HoldsForAllExponents .real := .of_off_all_cuts_real (repeated_at_minus_one_reduction InterpretationLaws.real)

theorem rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtConstantQuadratic_holds_complex :
    rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtConstantQuadratic.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (constant_quadratic InterpretationLaws.complex)

theorem rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtMinusOneWithLogarithmicDerivative_holds_complex :
    rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtMinusOneWithLogarithmicDerivative.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (repeated_at_minus_one_reduction InterpretationLaws.complex)

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update] $loc)

/-- The literal discriminant condition splits by degree and shifted exponent. -/
theorem rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtConstantQuadratic, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtRepeatedRootLogarithm, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten, discriminant, env] at ⊢
  · have hQ : ∀ᶠ u : ℝ in 𝓝 1, 0 < 1 + 2*u + u^2 :=
      (show ContinuousAt (fun u : ℝ => 1 + 2*u + u^2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hQ] with u hq
    read_chart [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, env, hq, hq.ne'] at ⊢
  · intro E _ env t ht
    have hd := ht.1 (.eq discriminant (z 0)) (by simp [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten])
    read_chart [discriminant, Int.cast_neg] at hd
    by_cases hc : env "c" = 0
    · have hb : env "b" = 0 := by by_contra h; exact pow_ne_zero 2 h (by simpa [hc] using hd)
      refine ⟨rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtConstantQuadratic, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtConstantQuadratic, constantQuadraticTests, hb, hc] at ⊢
    by_cases hp : env "p" = -1
    · refine ⟨rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtRepeatedRootLogarithm, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtRepeatedRootLogarithm, repeatedReciprocalTests, discriminant, Int.cast_neg, hd, hc, hp] at ⊢
    · have hp1 : env "p" + 1 ≠ 0 := by intro h; apply hp; linear_combination h
      refine ⟨rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, hc, hp1] at ⊢

/-- The literal discriminant condition splits by degree and shifted exponent. -/
theorem rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtConstantQuadratic, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtMinusOneWithLogarithmicDerivative, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "b" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten, discriminant, env] at ⊢
  · have hQ : ∀ᶠ u : ℂ in 𝓝 1, 1 + 2*u + u^2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun u : ℂ => 1 + 2*u + u^2) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ] with u hq
    read_chart [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, env, hq, Complex.slitPlane_ne_zero hq] at ⊢
  · intro E _ env t ht
    have hd := ht.1 (.eq discriminant (z 0)) (by simp [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAsWritten])
    read_chart [discriminant, Int.cast_neg] at hd
    by_cases hc : env "c" = 0
    · have hb : env "b" = 0 := by by_contra h; exact pow_ne_zero 2 h (by simpa [hc] using hd)
      refine ⟨rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtConstantQuadratic, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtConstantQuadratic, constantQuadraticTests, hb, hc] at ⊢
    by_cases hp : env "p" = -1
    · refine ⟨rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtMinusOneWithLogarithmicDerivative, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReductionAtMinusOneWithLogarithmicDerivative, repeatedReciprocalTests, discriminant, Int.cast_neg, hd, hc, hp] at ⊢
    · have hp1 : env "p" + 1 ≠ 0 := by intro h; apply hp; linear_combination h
      refine ⟨rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, hc, hp1] at ⊢

end OSR.Rubi
