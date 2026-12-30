module

public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsOfWrittenDiscriminants
public import OSR.Toolkit.CompletedSquareReciprocal
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample

@[expose] public section

/-! # Complete the square in the reciprocal instead of introducing a radical

The original integrand and its weight are used unchanged. The new residual
makes the completed-square kernel explicit and has no constant root head.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology
open OSR.Toolkit.CompletedSquareReciprocal (genuine normalizedReciprocal doubleOrder
  sparseY sparseTests sparse_reduction quarticY quarticTests quartic_reduction)

local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
namespace CompletedSquare02_04
abbrev x := Expr.var "x"
abbrev binomial := Expr.var "d" +ₑ Expr.var "e" *ₑ quarticY
abbrev poweredX (scale : String) := Expr.pow (Expr.var scale *ₑ x) (Expr.var "m")
end CompletedSquare02_04
open CompletedSquare02_04

private theorem positive_quartic (v : ℝ) : 0 < 1 + v ^ 2 + v ^ 4 := by
  positivity

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Expr.closed, Expr.variesWith, Expr.varList,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, Real.rpow_natCast,
    real_pow_ne_zero, real_pow_pos, real_powDefined_iff, intValue?_eq_some_iff, Function.update] $loc)

/-- Use the completed-square reciprocal throughout the genuine quadratic chart. -/
def rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionByCompletingTheSquare : CalculusRule :=
  { rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted with
    id := rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.id ++ "ByCompletingTheSquare"
    result := .var "I1"
    integrals := [("I1", (poweredX "f" *ₑ binomial) *ₑ normalizedReciprocal quarticY)]
    conditions := quarticTests }

theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionByCompletingTheSquare_holds_real :
    rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .real := .of_off_all_cuts_real (quartic_reduction InterpretationLaws.real (poweredX "f" *ₑ binomial))

theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionByCompletingTheSquare_holds_complex :
    rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (quartic_reduction InterpretationLaws.complex (poweredX "f" *ₑ binomial))

/-- The written tests already imply that the completed-square chart applies. -/
theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted [] [rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionByCompletingTheSquare] .real := by
  let env : String → ℝ := fun _ => 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, env] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with u hu
    change 0 < u at hu
    read_chart [rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion, env, hu, hu.ne', show (0 : ℝ) < 1 + u ^ 2 by positivity, (positive_quartic u).ne'] at ⊢
  · intro E _ env t ht
    have he := ht.1 genuine (by simp [rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, genuine])
    refine ⟨rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionByCompletingTheSquare, by simp, ?_, ht.2⟩
    simpa [rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionByCompletingTheSquare, quarticTests, List.forall_mem_cons] using he

/-- Use the completed-square reciprocal throughout the genuine quadratic chart. -/
def rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare : CalculusRule :=
  { rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted with
    id := rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "ByCompletingTheSquare"
    result := .var "I1"
    integrals := [("I1", (poweredX "f" *ₑ .pow binomial (.var "q")) *ₑ normalizedReciprocal quarticY)]
    conditions := quarticTests }

theorem rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare_holds_real :
    rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .real := .of_off_all_cuts_real (quartic_reduction InterpretationLaws.real (poweredX "f" *ₑ .pow binomial (.var "q")))

theorem rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare_holds_complex :
    rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (quartic_reduction InterpretationLaws.complex (poweredX "f" *ₑ .pow binomial (.var "q")))

/-- The written tests already imply that the completed-square chart applies. -/
theorem rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted [] [rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare] .real := by
  let env : String → ℝ := fun _ => 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, env] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with u hu
    change 0 < u at hu
    read_chart [rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, env, hu, hu.ne', show (0 : ℝ) < 1 + u ^ 2 by positivity, (positive_quartic u).ne'] at ⊢
  · intro E _ env t ht
    have he := ht.1 genuine (by simp [rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, genuine])
    refine ⟨rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare, by simp, ?_, ht.2⟩
    simpa [rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare, quarticTests, List.forall_mem_cons] using he

end OSR.Rubi
