module

public import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsOfWrittenDiscriminants
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.CompletedSquareReciprocal
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.PrincipalValues.Transfer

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
namespace CompletedSquare03_03
abbrev x := Expr.var "x"
abbrev binomial := Expr.var "d" +ₑ Expr.var "e" *ₑ sparseY
abbrev poweredX (scale : String) := Expr.pow (Expr.var scale *ₑ x) (Expr.var "m")
end CompletedSquare03_03
open CompletedSquare03_03

private theorem half_not_integer : ¬ ∃ k : ℤ, (1/2 : ℝ) = k := by
  rintro ⟨k, hk⟩
  have h : (2*k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * k = 1 by linarith)
  omega

private theorem positive_quadratic (v : ℝ) : 0 < 1 + v + v ^ 2 := by
  nlinarith [sq_nonneg (v + 1 / 2)]

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Expr.closed, Expr.variesWith, Expr.varList,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, Real.rpow_natCast,
    real_pow_ne_zero, real_pow_pos, real_powDefined_iff, intValue?_eq_some_iff, Function.update] $loc)

/-- Use the completed-square reciprocal throughout the genuine quadratic chart. -/
def rubi01_02_03_03Rule026BinomialOverTrinomialExpansionByCompletingTheSquare : CalculusRule :=
  { rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted with
    id := rubi01_02_03_03Rule026BinomialOverTrinomialExpansion.id ++ "ByCompletingTheSquare"
    result := .var "I1"
    integrals := [("I1", binomial *ₑ normalizedReciprocal sparseY)]
    conditions := sparseTests }

theorem rubi01_02_03_03Rule026BinomialOverTrinomialExpansionByCompletingTheSquare_holds_real :
    rubi01_02_03_03Rule026BinomialOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .real := .of_off_all_cuts_real (sparse_reduction InterpretationLaws.real binomial)

theorem rubi01_02_03_03Rule026BinomialOverTrinomialExpansionByCompletingTheSquare_holds_complex :
    rubi01_02_03_03Rule026BinomialOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (sparse_reduction InterpretationLaws.complex binomial)

/-- The written tests already imply that the completed-square chart applies. -/
theorem rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted [] [rubi01_02_03_03Rule026BinomialOverTrinomialExpansionByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "n2" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted, env] at ⊢
    exact fun k hk => half_not_integer ⟨k, hk⟩
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with u hu
    change 0 < u at hu
    read_chart [rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted, rubi01_02_03_03Rule026BinomialOverTrinomialExpansion, env, hu, hu.ne', (positive_quadratic u).ne', show (0 : ℝ) < 1 + u by linarith] at ⊢
  · intro E _ env t ht
    have he := ht.1 genuine (by simp [rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted, genuine])
    have hn := ht.1 doubleOrder (by simp [rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted, doubleOrder])
    refine ⟨rubi01_02_03_03Rule026BinomialOverTrinomialExpansionByCompletingTheSquare, by simp, ?_, ht.2⟩
    simpa [rubi01_02_03_03Rule026BinomialOverTrinomialExpansionByCompletingTheSquare, sparseTests, List.forall_mem_cons] using And.intro he hn

/-- Use the completed-square reciprocal throughout the genuine quadratic chart. -/
def rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionByCompletingTheSquare : CalculusRule :=
  { rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted with
    id := rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansion.id ++ "ByCompletingTheSquare"
    result := .var "I1"
    integrals := [("I1", (.pow binomial (.var "q")) *ₑ normalizedReciprocal sparseY)]
    conditions := sparseTests }

theorem rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionByCompletingTheSquare_holds_real :
    rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .real := .of_off_all_cuts_real (sparse_reduction InterpretationLaws.real (.pow binomial (.var "q")))

theorem rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionByCompletingTheSquare_holds_complex :
    rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (sparse_reduction InterpretationLaws.complex (.pow binomial (.var "q")))

/-- The written tests already imply that the completed-square chart applies. -/
theorem rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted [] [rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "n2" then 2 else if key = "q" then 1 / 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted, env] at ⊢
    exact fun k hk => half_not_integer ⟨k, hk⟩
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with u hu
    change 0 < u at hu
    read_chart [rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansion, env, hu, hu.ne', (positive_quadratic u).ne', show (0 : ℝ) < 1 + u by linarith] at ⊢
  · intro E _ env t ht
    have he := ht.1 genuine (by simp [rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted, genuine])
    have hn := ht.1 doubleOrder (by simp [rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted, doubleOrder])
    refine ⟨rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionByCompletingTheSquare, by simp, ?_, ht.2⟩
    simpa [rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionByCompletingTheSquare, sparseTests, List.forall_mem_cons] using And.intro he hn

end OSR.Rubi
