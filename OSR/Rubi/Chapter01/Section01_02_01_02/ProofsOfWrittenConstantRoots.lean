module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules007To074AndVersion4_16Rules065To116
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
public import OSR.Toolkit.CompletedSquarePower
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import Aesop.Frontend.Tactic
import Aesop.Main
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsWithPrincipalValues
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Written rules with constant square roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- The real source is regular near `1`, but the first residual uses a negative radicand. -/
theorem rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting_not_holds_real : ¬ rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting
  let env : String → ℝ := fun key => if key = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting, env, intValue?_eq_some_iff, FieldInterpretation.real]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting, env, hv, hv.ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- The real source is regular near `1`, but the first residual uses a negative radicand. -/
theorem rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion_not_holds_real : ¬ rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion
  let env : String → ℝ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion, env, intValue?_eq_some_iff, FieldInterpretation.real]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion, env, hv, hv.ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- The constant principal square root adds no restriction over `ℂ`. -/
theorem rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion_holds_complex : rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := by
  have h := rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion, rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients] at h ⊢
  intro env hc
  apply h env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  aesop

/-! ## Remove the constant radical from the residual -/

open OSR.Toolkit.CompletedSquarePower (squareBase tests quadratic_reduction binomial_reduction)
local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul

/-- Complete the square in the residual without taking a square root of a constant. -/
def rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingByCompletingTheSquare : CalculusRule :=
  { rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting with
    id := rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting.id ++ "ByCompletingTheSquare"
    conditions := tests
    result := .var "I1"
    integrals := [("I1", (Expr.pow (.var "d" +ₑ .var "e" *ₑ (.var "x")) (.var "m")) *ₑ (Expr.pow (squareBase (.var "b")) (.var "p")))] }

theorem rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingByCompletingTheSquare_holds_real :
    rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingByCompletingTheSquare.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (quadratic_reduction InterpretationLaws.real (by decide) rfl)

/-- The original tests require a nonzero leading coefficient, so this chart covers every written real source point. -/
theorem rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting [] [rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting, env,
      intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [CoverageReading.real, rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting, env, hv, hv.ne',
      PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation]
  · intro E _ env t h
    refine ⟨rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingByCompletingTheSquare, by simp, ?_, h.2⟩
    intro g hg
    have hg' : g = CompletedSquareReciprocal.genuine := List.mem_singleton.1 hg
    subst g
    exact h.1 _ (by simp [rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting, CompletedSquareReciprocal.genuine])


end OSR.Rubi
