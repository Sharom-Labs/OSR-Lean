module

public import OSR.Rubi.Chapter01.Section01_02_01_05Version4_16.StatedVersion4_16Rule007
public import OSR.Toolkit.WrittenQuadraticBinomialCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Algebraic
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Vanishing divisors in written reductions

The source stays regular on a neighborhood of the witness.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem half_not_int {K : Type} [NontriviallyNormedField K] [CharZero K]
    (k : ℤ) (h : (1 / 2 : K) = k) : False :=
  not_intCast_of_not_dvd (1) 2 (by field_simp; norm_num) (by omega) ⟨k, h⟩

private theorem base_0_real : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => v ^ 2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_0_complex : ∀ᶠ v in 𝓝 (1 : ℂ), v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => v ^ 2) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_1_real : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 1 + v + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + v + v ^ 2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_1_complex : ∀ᶠ v in 𝓝 (1 : ℂ), 1 + v + v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v + v ^ 2) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (a+b x+c x^2)^p (d+e x+f x^2)^q:7"
    conditions := [.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "q") (.int 0),
      .or (.nint (.var "q")) (.ge (.int 0) (.var "q")),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "a" then 0 else if s = "p" then -2 else if s = "q" then (1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact half_not_int
  · filter_upwards [base_0_real, base_1_real] with v h0 h1
    real_defined [r, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "a" then 0 else if s = "p" then -2 else if s = "q" then (1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction, env]
    exact half_not_int
  · filter_upwards [base_0_complex, base_1_complex] with v h0 h1
    complex_defined [r, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1]
  · intro Φ
    complex_defined [r, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction, env]

/-- At zero intercept, use the homogeneous primitive in an integration by parts. -/
def rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAtZeroBinomialIntercept : CalculusRule :=
  {rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction.id ++ "AtZeroBinomialIntercept"
    result := HomogeneousQuadraticReduction.result
    integrals := HomogeneousQuadraticReduction.integrals
    conditions := HomogeneousQuadraticReduction.conditions }

theorem rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAtZeroBinomialIntercept_holds_real :
    rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAtZeroBinomialIntercept.HoldsForAllExponents .real :=
  HomogeneousQuadraticReduction.holds_of_laws PowerDerivativeLaws.real

theorem rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAtZeroBinomialIntercept_holds_complex :
    rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAtZeroBinomialIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| HomogeneousQuadraticReduction.holds_of_laws PowerDerivativeLaws.complex



open WrittenQuadraticBinomialCoverage

/-- Retain only the edition's literal selectors, not the nonzero matching coefficients. -/
def rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted with
    id := rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction.id ++ "AsWritten"
    conditions := rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted.conditions.take 4 }

/-- With zero quadratic slope the first power is a constant multiplier. -/
def rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAtConstantBinomial : CalculusRule :=
  { rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten with
    id := rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction.id ++ "AtConstantBinomial"
    conditions := [zeroSlope]
    result := constantResult
    integrals := [("I1", constantResidual)] }

theorem rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAtConstantBinomial_holds_real :
    rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAtConstantBinomial.HoldsForAllExponents .real :=
  stationary_holds InterpretationLaws.real

theorem rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAtConstantBinomial_holds_complex :
    rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAtConstantBinomial.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary_holds InterpretationLaws.complex)

/-- At `x=1`, `a=0`, `c=d=e=f=1`, `p=-2`, and `q=1/2`, the
written selectors hold and the source has a value locally. The result
inverts a zero scalar. -/
theorem rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  intro hw
  apply rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real
  intro env hc
  exact hw env (fun test ht => hc test (List.mem_of_mem_take ht))

def rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten.heads : List OSR.HeadSemantics := []

theorem rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten.CoveredByVariants rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten.heads [rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAtZeroBinomialIntercept, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAtConstantBinomial] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro _ (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · let env : String → ℝ := fun s => if s = "a" then 0 else if s = "p" then -2 else if s = "q" then (1 / 2) else 1
    refine ⟨.none, env, 1, by simp [HeadInterpretation.Admits, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten.heads], ?_, ?_⟩
    · intro z hz
      simp only [rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted, List.take, List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;>
        real_defined [CoverageReading.real, ConditionHoldsWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation,
          intValue?_eq_some_iff, env]
      exact half_not_int
    · filter_upwards [base_0_real, base_1_real] with t h0 h1
      real_defined [CoverageReading.real, ConditionHoldsWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation,
        rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten,
        rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted,
        rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction, env, Function.update, h0, h0.ne', h1, h1.ne']
  · intro E _
    refine coversAt_real E (by simp [rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted, belowPole, HomogeneousQuadraticReduction.p]) ?_ rfl rfl ?_
    · intro z hz
      simp only [rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction, List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · intro env t h variant hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> exact h.2

/-- At `x=1`, `a=0`, `c=d=e=f=1`, `p=-2`, and `q=1/2`, the
written selectors hold and the source has a value locally. The result
inverts a zero scalar. -/
theorem rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  intro hw
  apply rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex
  intro env hc
  exact hw env (fun test ht => hc test (List.mem_of_mem_take ht))

theorem rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten.CoveredByVariants rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten.heads [rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAtZeroBinomialIntercept, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAtConstantBinomial] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro _ (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · let env : String → ℂ := fun s => if s = "a" then 0 else if s = "p" then -2 else if s = "q" then (1 / 2) else 1
    refine ⟨.none, env, 1, by simp [HeadInterpretation.Admits, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten.heads], ?_, ?_⟩
    · intro z hz
      simp only [rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted, List.take, List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;>
        complex_defined [CoverageReading.complex, FieldInterpretation.complex, PowerExtension.complexWithHeads, PowerExtension.complex, FieldInterpretation.withHeadInterpretation,
          intValue?_eq_some_iff, env]
      exact half_not_int
    · filter_upwards [base_0_complex, base_1_complex] with t h0 h1
      complex_defined [CoverageReading.complex, FieldInterpretation.complex, PowerExtension.complexWithHeads, PowerExtension.complex, FieldInterpretation.withHeadInterpretation,
        rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten,
        rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted,
        rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1]
  · intro E _
    refine coversAt_complex E (by simp [rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReductionAsPrinted, belowPole, HomogeneousQuadraticReduction.p]) ?_ rfl rfl ?_
    · intro z hz
      simp only [rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction, List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · intro env t h variant hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> exact h.2

end OSR.Rubi
