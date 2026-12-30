module

public import OSR.Rubi.Chapter01.Section01_02_03_06.ProofsOfWrittenDiscriminants
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.CompletedSquareReciprocal
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section

/-! # Complete the square with an untouched polynomial weight

The written denominator is quadratic in `x^n`. The new residual uses
its completed-square form, with no radical of the discriminant. The
polynomial metavariable is still evaluated at `x` exactly as in the
source. The completed-square calculation does not use the polynomial
selector; it works for every defined weight. Coverage nevertheless reads
the whole original selector list using the original head interpretation.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.CompletedSquareReciprocal (genuine sparseTests doubleOrder sparseY normalizedReciprocal sparse_reduction)

namespace CompletedSquare03_06
abbrev v := Expr.var
abbrev mul := Expr.app2 BinaryOperation.mul
abbrev polynomial : Expr := .fn "Pq" (.args [v "x"])
end CompletedSquare03_06
open CompletedSquare03_06

/-- Retain the exact source and replace its reciprocal by the same centered kernel. -/
def rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionByCompletingTheSquare : CalculusRule :=
  { rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted with
    id := rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansion.id ++ "ByCompletingTheSquare"
    result := v "I1"
    integrals := [("I1", mul (mul (.pow (mul (v "d") (v "x")) (v "m")) polynomial) (normalizedReciprocal sparseY))]
    conditions := sparseTests }

noncomputable def rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionByCompletingTheSquare.heads : List HeadSemantics :=
  rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted.heads

/-- The factorization works for any interpretation satisfying the original head contract. -/
theorem rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionByCompletingTheSquare_holds_real :
    rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionByCompletingTheSquare.heads .real :=
  .of_off_all_cuts_real
    ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionByCompletingTheSquare.heads, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted.heads, Heads.isPolynomial],
      fun E _ => sparse_reduction (InterpretationLaws.realWithHeads E) (mul (.pow (mul (v "d") (v "x")) (v "m")) polynomial)⟩

/-- No new complex cuts are required by the completed-square denominator. -/
theorem rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionByCompletingTheSquare_holds_complex :
    rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionByCompletingTheSquare.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionByCompletingTheSquare.heads .complex :=
  .of_off_all_cuts (by decide)
    ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionByCompletingTheSquare.heads, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted.heads, Heads.isPolynomial],
      fun E _ => sparse_reduction (InterpretationLaws.complexWithHeads E) (mul (.pow (mul (v "d") (v "x")) (v "m")) polynomial)⟩

private theorem positive_quadratic (v : ℝ) : 0 < 1 + v + v ^ 2 := by
  nlinarith [sq_nonneg (v + 1 / 2)]

private noncomputable def constantPolyHead : HeadInterpretation ℝ :=
  {HeadInterpretation.ofList [(Heads.isPolynomial.sym, Heads.isPolynomialMeaning)] with
    fn := fun _ _ => 1
    fnDefined := fun _ _ => True }

private theorem constantPolyHead_admits :
    constantPolyHead.Admits HeadSemantics.real rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted.heads := by
  intro h hh m hm
  simp only [rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted.heads, List.mem_singleton] at hh
  subst h
  simp only [Heads.isPolynomial, Option.some.injEq] at hm
  subst m
  simp [HeadInterpretation.GivesMeaning, constantPolyHead, HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomialMeaning]

/-- Every source point with the written tests also satisfies the completed-square chart. -/
theorem rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted.heads [rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionByCompletingTheSquare] .real := by
  let env : String → ℝ := fun key => if key = "n2" then 2 else 1
  have K := PowerDerivativeLaws.realWithHeads constantPolyHead
  refine ⟨by simp, ?_, ⟨constantPolyHead, env, 1, constantPolyHead_admits, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · norm_num [rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansion, env,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, K.pow_two, CoverageReading.real,
      constantPolyHead, HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomial,
      Heads.isPolynomialMeaning]
    refine ⟨trivial, ⟨⟨0, ⟨trivial, trivial⟩, trivial⟩, trivial⟩, ⟨1, ?_⟩⟩
    intro v
    exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, by change (1 : ℝ) = Polynomial.eval v 1; simp⟩
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    have hp1 : (PowerExtension.realWithHeads constantPolyHead).pow v 1 = v := by
      simpa using (K.pow_int v 1)
    have hd1 : (PowerExtension.realWithHeads constantPolyHead).powDefined v 1 := by
      have := K.int_defined v (1 : ℤ)
      simpa [hv.ne'] using this
    have hd2 : (PowerExtension.realWithHeads constantPolyHead).powDefined v 2 := by
      have := K.int_defined v (2 : ℤ)
      simpa [hv.ne'] using this
    norm_num [rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansion, env,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      Expr.args, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_two,
      CoverageReading.real, constantPolyHead, hv, hv.ne', hp1, hd1, hd2, (positive_quadratic v).ne']
  · intro E _ env t ht
    have he := ht.1 genuine (by simp [rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted, genuine])
    have hn := ht.1 doubleOrder (by simp [rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted, doubleOrder])
    refine ⟨rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionByCompletingTheSquare, by simp, ?_, ht.2⟩
    simpa [rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionByCompletingTheSquare, sparseTests, List.forall_mem_cons] using And.intro he hn

end OSR.Rubi
