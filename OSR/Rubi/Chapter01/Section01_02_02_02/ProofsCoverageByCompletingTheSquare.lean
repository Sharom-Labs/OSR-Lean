module

public import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsOfWrittenDiscriminants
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
namespace CompletedSquare02_02
abbrev x := Expr.var "x"
abbrev binomial := Expr.var "d" +ₑ Expr.var "e" *ₑ quarticY
abbrev poweredX (scale : String) := Expr.pow (Expr.var scale *ₑ x) (Expr.var "m")
end CompletedSquare02_02
open CompletedSquare02_02

private theorem positive_quartic (v : ℝ) : 0 < 1 + v ^ 2 + v ^ 4 := by
  positivity

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Expr.closed, Expr.variesWith, Expr.varList,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, Real.rpow_natCast,
    real_pow_ne_zero, real_pow_pos, real_powDefined_iff, intValue?_eq_some_iff, Function.update] $loc)

/-- Use the completed-square reciprocal throughout the genuine quadratic chart. -/
def rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByCompletingTheSquare : CalculusRule :=
  { rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted with
    id := rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansion.id ++ "ByCompletingTheSquare"
    result := .var "I1"
    integrals := [("I1", (poweredX "d") *ₑ normalizedReciprocal quarticY)]
    conditions := quarticTests }

theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByCompletingTheSquare_holds_real :
    rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .real := .of_off_all_cuts_real (quartic_reduction InterpretationLaws.real (poweredX "d"))

theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByCompletingTheSquare_holds_complex :
    rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (quartic_reduction InterpretationLaws.complex (poweredX "d"))

/-- The written tests already imply that the completed-square chart applies. -/
theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted [] [rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "m" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted, env] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with u hu
    change 0 < u at hu
    read_chart [rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansion, env, hu, hu.ne', (positive_quartic u).ne'] at ⊢
  · intro E _ env t ht
    have he := ht.1 genuine (by simp [rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted, genuine])
    refine ⟨rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByCompletingTheSquare, by simp, ?_, ht.2⟩
    simpa [rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByCompletingTheSquare, quarticTests, List.forall_mem_cons] using he

/-- Use the completed-square reciprocal throughout the genuine quadratic chart. -/
def rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByCompletingTheSquare : CalculusRule :=
  { rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted with
    id := rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansion.id ++ "ByCompletingTheSquare"
    result := .var "I1"
    integrals := [("I1", (poweredX "d") *ₑ normalizedReciprocal quarticY)]
    conditions := quarticTests }

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByCompletingTheSquare_holds_real :
    rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .real := .of_off_all_cuts_real (quartic_reduction InterpretationLaws.real (poweredX "d"))

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByCompletingTheSquare_holds_complex :
    rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (quartic_reduction InterpretationLaws.complex (poweredX "d"))

/-- The written tests already imply that the completed-square chart applies. -/
theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted [] [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "m" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted, env] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with u hu
    change 0 < u at hu
    read_chart [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansion, env, hu, hu.ne', (positive_quartic u).ne'] at ⊢
  · intro E _ env t ht
    have he := ht.1 genuine (by simp [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted, genuine])
    refine ⟨rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByCompletingTheSquare, by simp, ?_, ht.2⟩
    simpa [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByCompletingTheSquare, quarticTests, List.forall_mem_cons] using he

/-- Use the completed-square reciprocal throughout the genuine quadratic chart. -/
def rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByCompletingTheSquare : CalculusRule :=
  { rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted with
    id := rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansion.id ++ "ByCompletingTheSquare"
    result := .var "I1"
    integrals := [("I1", (poweredX "d") *ₑ normalizedReciprocal quarticY)]
    conditions := quarticTests }

theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByCompletingTheSquare_holds_real :
    rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .real := .of_off_all_cuts_real (quartic_reduction InterpretationLaws.real (poweredX "d"))

theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByCompletingTheSquare_holds_complex :
    rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (quartic_reduction InterpretationLaws.complex (poweredX "d"))

/-- The written tests already imply that the completed-square chart applies. -/
theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted [] [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "m" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted, env] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with u hu
    change 0 < u at hu
    read_chart [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansion, env, hu, hu.ne', (positive_quartic u).ne'] at ⊢
  · intro E _ env t ht
    have he := ht.1 genuine (by simp [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted, genuine])
    refine ⟨rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByCompletingTheSquare, by simp, ?_, ht.2⟩
    simpa [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByCompletingTheSquare, quarticTests, List.forall_mem_cons] using he

end OSR.Rubi
