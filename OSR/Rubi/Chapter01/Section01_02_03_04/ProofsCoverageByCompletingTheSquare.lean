module

public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsOfWrittenDiscriminants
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
namespace CompletedSquare03_04
abbrev x := Expr.var "x"
abbrev binomial := Expr.var "d" +ₑ Expr.var "e" *ₑ sparseY
abbrev poweredX (scale : String) := Expr.pow (Expr.var scale *ₑ x) (Expr.var "m")
end CompletedSquare03_04
open CompletedSquare03_04

private theorem positive_quadratic (v : ℝ) : 0 < 1 + v + v ^ 2 := by
  nlinarith [sq_nonneg (v + 1 / 2)]

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Expr.closed, Expr.variesWith, Expr.varList,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, Real.rpow_natCast,
    real_pow_ne_zero, real_pow_pos, real_powDefined_iff, intValue?_eq_some_iff, Function.update] $loc)

/-- Use the completed-square reciprocal throughout the genuine quadratic chart. -/
def rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionByCompletingTheSquare : CalculusRule :=
  { rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted with
    id := rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansion.id ++ "ByCompletingTheSquare"
    result := .var "I1"
    integrals := [("I1", (poweredX "f" *ₑ binomial) *ₑ normalizedReciprocal sparseY)]
    conditions := sparseTests }

theorem rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionByCompletingTheSquare_holds_real :
    rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .real := .of_off_all_cuts_real (sparse_reduction InterpretationLaws.real (poweredX "f" *ₑ binomial))

theorem rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionByCompletingTheSquare_holds_complex :
    rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (sparse_reduction InterpretationLaws.complex (poweredX "f" *ₑ binomial))

/-- The written tests already imply that the completed-square chart applies. -/
theorem rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted [] [rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "n2" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted, env] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with u hu
    change 0 < u at hu
    read_chart [rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansion, env, hu, hu.ne', show (0 : ℝ) < 1 + u by positivity, (positive_quadratic u).ne'] at ⊢
  · intro E _ env t ht
    have he := ht.1 genuine (by simp [rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted, genuine])
    have hn := ht.1 doubleOrder (by simp [rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted, doubleOrder])
    refine ⟨rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionByCompletingTheSquare, by simp, ?_, ht.2⟩
    simpa [rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionByCompletingTheSquare, sparseTests, List.forall_mem_cons] using And.intro he hn

/-- Use the completed-square reciprocal throughout the genuine quadratic chart. -/
def rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByCompletingTheSquare : CalculusRule :=
  { rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted with
    id := rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansion.id ++ "ByCompletingTheSquare"
    result := .var "I1"
    integrals := [("I1", (poweredX "f" *ₑ .pow binomial (.var "q")) *ₑ normalizedReciprocal sparseY)]
    conditions := sparseTests }

theorem rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByCompletingTheSquare_holds_real :
    rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .real := .of_off_all_cuts_real (sparse_reduction InterpretationLaws.real (poweredX "f" *ₑ .pow binomial (.var "q")))

theorem rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByCompletingTheSquare_holds_complex :
    rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (sparse_reduction InterpretationLaws.complex (poweredX "f" *ₑ .pow binomial (.var "q")))

/-- The written tests already imply that the completed-square chart applies. -/
theorem rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted [] [rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "n2" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, env] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with u hu
    change 0 < u at hu
    read_chart [rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansion, env, hu, hu.ne', show (0 : ℝ) < 1 + u by positivity, (positive_quadratic u).ne'] at ⊢
  · intro E _ env t ht
    have he := ht.1 genuine (by simp [rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, genuine])
    have hn := ht.1 doubleOrder (by simp [rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, doubleOrder])
    refine ⟨rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByCompletingTheSquare, by simp, ?_, ht.2⟩
    simpa [rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByCompletingTheSquare, sparseTests, List.forall_mem_cons] using And.intro he hn

end OSR.Rubi
