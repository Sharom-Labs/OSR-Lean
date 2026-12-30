module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedRules009To011
public import OSR.Toolkit.CompletedSquarePower
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Written rules with constant square roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- The real source is regular near `1`, but the first residual uses a negative radicand. -/
theorem rubi01_02_01_04Rule009TwoQuadraticPowersRewriting_not_holds_real : ¬ rubi01_02_01_04Rule009TwoQuadraticPowersRewriting.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Rule009TwoQuadraticPowersRewriting
  let env : String → ℝ := fun key => if key = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_01_04Rule009TwoQuadraticPowersRewriting, env, intValue?_eq_some_iff, FieldInterpretation.real]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_01_04Rule009TwoQuadraticPowersRewriting, env, hv, hv.ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_01_04Rule009TwoQuadraticPowersRewriting, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- The real source is regular near `1`, but the first residual uses a negative radicand. -/
theorem rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewriting_not_holds_real : ¬ rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewriting
  let env : String → ℝ := fun key => if key = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewriting, env, intValue?_eq_some_iff, FieldInterpretation.real]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewriting, env, hv, hv.ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewriting, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- The real source is regular near `1`, but the first residual uses a negative radicand. -/
theorem rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewriting_not_holds_real : ¬ rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewriting
  let env : String → ℝ := fun key => if key = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewriting, env, intValue?_eq_some_iff, FieldInterpretation.real]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewriting, env, hv, hv.ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewriting, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-! ## Remove the constant radical from the residual -/

open OSR.Toolkit.CompletedSquarePower (squareBase tests quadratic_reduction binomial_reduction)
local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local notation "x₂" => Expr.pow (Expr.var "x") (Expr.int 2)

/-- Complete the square in the residual without taking a square root of a constant. -/
def rubi01_02_01_04Rule009TwoQuadraticPowersRewritingByCompletingTheSquare : CalculusRule :=
  { rubi01_02_01_04Rule009TwoQuadraticPowersRewriting with
    id := rubi01_02_01_04Rule009TwoQuadraticPowersRewriting.id ++ "ByCompletingTheSquare"
    conditions := tests
    result := .var "I1"
    integrals := [("I1", (Expr.pow (.var "d" +ₑ .var "e" *ₑ (.var "x") +ₑ .var "f" *ₑ x₂) (.var "q")) *ₑ (Expr.pow (squareBase (.var "b")) (.var "p")))] }

theorem rubi01_02_01_04Rule009TwoQuadraticPowersRewritingByCompletingTheSquare_holds_real :
    rubi01_02_01_04Rule009TwoQuadraticPowersRewritingByCompletingTheSquare.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (quadratic_reduction InterpretationLaws.real (by decide) rfl)

/-- The original tests require a nonzero leading coefficient, so this chart covers every written real source point. -/
theorem rubi01_02_01_04Rule009TwoQuadraticPowersRewriting_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_04Rule009TwoQuadraticPowersRewriting [] [rubi01_02_01_04Rule009TwoQuadraticPowersRewritingByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, rubi01_02_01_04Rule009TwoQuadraticPowersRewriting, env,
      intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [CoverageReading.real, rubi01_02_01_04Rule009TwoQuadraticPowersRewriting, env, hv, hv.ne',
      PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation]
  · intro E _ env t h
    refine ⟨rubi01_02_01_04Rule009TwoQuadraticPowersRewritingByCompletingTheSquare, by simp, ?_, h.2⟩
    intro g hg
    have hg' : g = CompletedSquareReciprocal.genuine := List.mem_singleton.1 hg
    subst g
    exact h.1 _ (by simp [rubi01_02_01_04Rule009TwoQuadraticPowersRewriting, CompletedSquareReciprocal.genuine])

/-- Complete the square in the residual without taking a square root of a constant. -/
def rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewritingByCompletingTheSquare : CalculusRule :=
  { rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewriting with
    id := rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewriting.id ++ "ByCompletingTheSquare"
    conditions := tests
    result := .var "I1"
    integrals := [("I1", (Expr.pow (.var "d" +ₑ .var "f" *ₑ x₂) (.var "q")) *ₑ (Expr.pow (squareBase (.var "b")) (.var "p")))] }

theorem rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewritingByCompletingTheSquare_holds_real :
    rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewritingByCompletingTheSquare.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (quadratic_reduction InterpretationLaws.real (by decide) rfl)

/-- The original tests require a nonzero leading coefficient, so this chart covers every written real source point. -/
theorem rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewriting_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewriting [] [rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewritingByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewriting, env,
      intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [CoverageReading.real, rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewriting, env, hv, hv.ne',
      PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation]
  · intro E _ env t h
    refine ⟨rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewritingByCompletingTheSquare, by simp, ?_, h.2⟩
    intro g hg
    have hg' : g = CompletedSquareReciprocal.genuine := List.mem_singleton.1 hg
    subst g
    exact h.1 _ (by simp [rubi01_02_01_04Rule010QuadraticPowerTimesQuadraticBinomialPowerRewriting, CompletedSquareReciprocal.genuine])

/-- Complete the square in the residual without taking a square root of a constant. -/
def rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingByCompletingTheSquare : CalculusRule :=
  { rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewriting with
    id := rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewriting.id ++ "ByCompletingTheSquare"
    conditions := tests
    result := .var "I1"
    integrals := [("I1", (Expr.pow (.var "d" +ₑ .var "e" *ₑ (.var "x") +ₑ .var "f" *ₑ x₂) (.var "q")) *ₑ (Expr.pow (squareBase (.int 0)) (.var "p")))] }

theorem rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingByCompletingTheSquare_holds_real :
    rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingByCompletingTheSquare.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (binomial_reduction InterpretationLaws.real (by decide) rfl)

/-- The original tests require a nonzero leading coefficient, so this chart covers every written real source point. -/
theorem rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewriting_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewriting [] [rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewriting, env,
      intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [CoverageReading.real, rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewriting, env, hv, hv.ne',
      PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation]
  · intro E _ env t h
    refine ⟨rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingByCompletingTheSquare, by simp, ?_, h.2⟩
    intro g hg
    have hg' : g = CompletedSquareReciprocal.genuine := List.mem_singleton.1 hg
    subst g
    exact h.1 _ (by simp [rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewriting, CompletedSquareReciprocal.genuine])

end OSR.Rubi
