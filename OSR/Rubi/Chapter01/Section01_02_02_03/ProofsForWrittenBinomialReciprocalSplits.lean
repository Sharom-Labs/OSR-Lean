module

public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To027OfQuadraticBinomialPowerTimesOrOverQuartic
public import OSR.Toolkit.BinomialReciprocalSplit
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Split the written reciprocal without its constant square root

The published selector permits a regular source with an undefined constant
root. Splitting the numerator into its two monomials keeps the denominator
whole and needs no extra condition.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample OSR.Toolkit.BinomialReciprocalSplit

namespace WrittenQuarticBinomialSplit

abbrev discriminantExpr := add (.pow (v "b") (z 2)) (mul (mul (mul (z (-1)) (z 4)) (v "a")) (v "c"))
abbrev balance := add (mul (v "c") (.pow (v "d") (z 2))) (mul (mul (z (-1)) (v "a")) (.pow (v "e") (z 2)))
abbrev writtenTests : List Condition := [.ne discriminantExpr (z 0), .eq balance (z 0), .ge (z 0) discriminantExpr]
abbrev coordinate := Expr.pow (v "x") (z 2)
abbrev quartic := add (add (v "a") (mul (v "b") coordinate)) (mul (v "c") (.pow (v "x") (z 4)))

end WrittenQuarticBinomialSplit
open WrittenQuarticBinomialSplit

/-- Preserve the published comparisons and discard the extra nonzero-coefficient tests. -/
def rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansion with
    id := rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansion.id ++ "AsPrinted"
    conditions := writtenTests }

/-- Split the binomial numerator over the unchanged denominator. -/
def rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionBySplittingWeight : CalculusRule :=
  chart rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansion (rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansion.id ++ "BySplittingWeight") coordinate quartic

theorem rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionBySplittingWeight_holds_real : rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionBySplittingWeight.HoldsForAllExponents .real :=
  chart_holds_real rfl rfl rfl

theorem rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionBySplittingWeight_holds_complex : rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionBySplittingWeight.HoldsForAllExponents .complex :=
  chart_holds_complex rfl rfl rfl (by decide)

private def realWitness (_ : String) : ℝ := 1
private def complexWitness (s : String) : ℂ :=
  if s = "a" ∨ s = "c" then 0 else if s = "b" then Complex.I else 1

local macro "read_case_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansion, writtenTests,
    discriminantExpr, balance, realWitness, v, z, add, mul, reciprocal, CoverageReading.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Real.rpow_natCast, $ts,*])

local macro "read_case_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansion, writtenTests,
    discriminantExpr, balance, complexWitness, v, z, add, mul, reciprocal, CoverageReading.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, CalculusRule.varyingVariables,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, FieldInterpretation.complex,
    Function.update, PowerExtension.complex, Complex.cpow_natCast, Complex.cpow_neg_one,
    Complex.I_sq, intValue?_eq_some_iff, assignmentWithIntegralValues, List.lookup, $ts,*])

private theorem real_source : (CoverageReading.real .none).SourceAt rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted realWitness 1 := by
  refine ⟨?_, ?_⟩
  · read_case_real []
  · refine eventually_near_one_of_half_lt_lt_two fun t ht _ => ?_
    have hp : 0 < t := by linarith
    have hq : 0 < 1 + t^2 + t^4 := by positivity
    read_case_real [hp, hq, hp.ne', hq.ne']

private theorem complex_source : (CoverageReading.complex .none).SourceAt rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted complexWitness 1 := by
  refine ⟨?_, ?_⟩
  · read_case_complex []
  · filter_upwards [eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)] with t ht
    read_case_complex [ht, Complex.I_ne_zero]

/-- The written result has no real value at a regular positive source. -/
theorem rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted) rfl ?_ realWitness 1 real_source.1 real_source.2 ?_
  · simp [rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansion, List.lookup]
  · intro Φ
    read_case_real [assignmentWithIntegralValues]

/-- At actual degree loss the written result still requires the reciprocal of the quartic coefficient. -/
theorem rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted) rfl ?_ complexWitness 1 complex_source.1 complex_source.2 ?_
  · simp [rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansion, List.lookup]
  · intro Φ
    read_case_complex []

theorem rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted_covered_by_variants_real :
    rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionBySplittingWeight] .real :=
  chart_covers_real real_source rfl rfl

theorem rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionBySplittingWeight] .complex :=
  chart_covers_complex complex_source rfl rfl rfl

end OSR.Rubi
