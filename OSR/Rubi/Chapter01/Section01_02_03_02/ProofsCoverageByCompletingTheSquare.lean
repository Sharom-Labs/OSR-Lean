module

public import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsOfWrittenDiscriminants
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
namespace CompletedSquare03_02
abbrev x := Expr.var "x"
abbrev binomial := Expr.var "d" +ₑ Expr.var "e" *ₑ sparseY
abbrev poweredX (scale : String) := Expr.pow (Expr.var scale *ₑ x) (Expr.var "m")
end CompletedSquare03_02
open CompletedSquare03_02

private theorem positive_quadratic (v : ℝ) : 0 < 1 + v + v ^ 2 := by
  nlinarith [sq_nonneg (v + 1 / 2)]

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Expr.closed, Expr.variesWith, Expr.varList,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, Real.rpow_natCast,
    real_pow_ne_zero, real_pow_pos, real_powDefined_iff, intValue?_eq_some_iff, Function.update] $loc)

/-- Use the completed-square reciprocal throughout the genuine quadratic chart. -/
def rubi01_02_03_02Rule025XPowerOverTrinomialExpansionByCompletingTheSquare : CalculusRule :=
  { rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted with
    id := rubi01_02_03_02Rule025XPowerOverTrinomialExpansion.id ++ "ByCompletingTheSquare"
    result := .var "I1"
    integrals := [("I1", (poweredX "d") *ₑ normalizedReciprocal sparseY)]
    conditions := sparseTests }

theorem rubi01_02_03_02Rule025XPowerOverTrinomialExpansionByCompletingTheSquare_holds_real :
    rubi01_02_03_02Rule025XPowerOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .real := .of_off_all_cuts_real (sparse_reduction InterpretationLaws.real (poweredX "d"))

theorem rubi01_02_03_02Rule025XPowerOverTrinomialExpansionByCompletingTheSquare_holds_complex :
    rubi01_02_03_02Rule025XPowerOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (sparse_reduction InterpretationLaws.complex (poweredX "d"))

/-- The written tests already imply that the completed-square chart applies. -/
theorem rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted [] [rubi01_02_03_02Rule025XPowerOverTrinomialExpansionByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "n2" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted, env] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with u hu
    change 0 < u at hu
    read_chart [rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule025XPowerOverTrinomialExpansion, env, hu, hu.ne', (positive_quadratic u).ne'] at ⊢
  · intro E _ env t ht
    have he := ht.1 genuine (by simp [rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted, genuine])
    have hn := ht.1 doubleOrder (by simp [rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted, doubleOrder])
    refine ⟨rubi01_02_03_02Rule025XPowerOverTrinomialExpansionByCompletingTheSquare, by simp, ?_, ht.2⟩
    simpa [rubi01_02_03_02Rule025XPowerOverTrinomialExpansionByCompletingTheSquare, sparseTests, List.forall_mem_cons] using And.intro he hn

/-- Use the completed-square reciprocal throughout the genuine quadratic chart. -/
def rubi01_02_03_02Rule026XPowerOverTrinomialExpansionByCompletingTheSquare : CalculusRule :=
  { rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted with
    id := rubi01_02_03_02Rule026XPowerOverTrinomialExpansion.id ++ "ByCompletingTheSquare"
    result := .var "I1"
    integrals := [("I1", (poweredX "d") *ₑ normalizedReciprocal sparseY)]
    conditions := sparseTests }

theorem rubi01_02_03_02Rule026XPowerOverTrinomialExpansionByCompletingTheSquare_holds_real :
    rubi01_02_03_02Rule026XPowerOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .real := .of_off_all_cuts_real (sparse_reduction InterpretationLaws.real (poweredX "d"))

theorem rubi01_02_03_02Rule026XPowerOverTrinomialExpansionByCompletingTheSquare_holds_complex :
    rubi01_02_03_02Rule026XPowerOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (sparse_reduction InterpretationLaws.complex (poweredX "d"))

/-- The written tests already imply that the completed-square chart applies. -/
theorem rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted [] [rubi01_02_03_02Rule026XPowerOverTrinomialExpansionByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "n2" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted, env] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with u hu
    change 0 < u at hu
    read_chart [rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule026XPowerOverTrinomialExpansion, env, hu, hu.ne', (positive_quadratic u).ne'] at ⊢
  · intro E _ env t ht
    have he := ht.1 genuine (by simp [rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted, genuine])
    have hn := ht.1 doubleOrder (by simp [rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted, doubleOrder])
    refine ⟨rubi01_02_03_02Rule026XPowerOverTrinomialExpansionByCompletingTheSquare, by simp, ?_, ht.2⟩
    simpa [rubi01_02_03_02Rule026XPowerOverTrinomialExpansionByCompletingTheSquare, sparseTests, List.forall_mem_cons] using And.intro he hn

/-- Use the completed-square reciprocal throughout the genuine quadratic chart. -/
def rubi01_02_03_02Rule034XPowerOverTrinomialExpansionByCompletingTheSquare : CalculusRule :=
  { rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted with
    id := rubi01_02_03_02Rule034XPowerOverTrinomialExpansion.id ++ "ByCompletingTheSquare"
    result := .var "I1"
    integrals := [("I1", (poweredX "d") *ₑ normalizedReciprocal sparseY)]
    conditions := sparseTests }

theorem rubi01_02_03_02Rule034XPowerOverTrinomialExpansionByCompletingTheSquare_holds_real :
    rubi01_02_03_02Rule034XPowerOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .real := .of_off_all_cuts_real (sparse_reduction InterpretationLaws.real (poweredX "d"))

theorem rubi01_02_03_02Rule034XPowerOverTrinomialExpansionByCompletingTheSquare_holds_complex :
    rubi01_02_03_02Rule034XPowerOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (sparse_reduction InterpretationLaws.complex (poweredX "d"))

/-- The written tests already imply that the completed-square chart applies. -/
theorem rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted [] [rubi01_02_03_02Rule034XPowerOverTrinomialExpansionByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "n2" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted, env] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with u hu
    change 0 < u at hu
    read_chart [rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule034XPowerOverTrinomialExpansion, env, hu, hu.ne', (positive_quadratic u).ne'] at ⊢
  · intro E _ env t ht
    have he := ht.1 genuine (by simp [rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted, genuine])
    have hn := ht.1 doubleOrder (by simp [rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted, doubleOrder])
    refine ⟨rubi01_02_03_02Rule034XPowerOverTrinomialExpansionByCompletingTheSquare, by simp, ?_, ht.2⟩
    simpa [rubi01_02_03_02Rule034XPowerOverTrinomialExpansionByCompletingTheSquare, sparseTests, List.forall_mem_cons] using And.intro he hn

end OSR.Rubi
