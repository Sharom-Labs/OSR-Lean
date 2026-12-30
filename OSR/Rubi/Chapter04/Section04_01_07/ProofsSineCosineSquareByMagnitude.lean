module

public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules001To076
public import OSR.Toolkit.AffineMagnitudeReduction
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit (affineMagnitudeScale normalizedAffinePower affine_magnitude_reduction_holds
  AffineMagnitudeLaws InterpretationLaws)

/-- Use only the printed half-order and nonpositive-intercept selectors. -/
def rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten : CalculusRule :=
  { rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewriting with
    id := "integration.rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten"
    conditions := [.eq (.pow (v "p") (.int 2)) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))),
      .ge (.int 0) (v "a")] }

def sineCosineSquare : Expr :=
  let phase := add (v "e") (mul (v "f") (v "x"))
  .pow (add (mul (v "c") (.app1 .sin phase)) (mul (v "d") (.app1 .cos phase))) (.int 2)

/-- The sum of magnitudes is positive at every defined source point, even if `a = 0`. -/
def rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude : CalculusRule :=
  { rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewriting with
    id := "integration.rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:34"
    result := mul (.pow affineMagnitudeScale (v "p")) (v "I1")
    integrals := [("I1", normalizedAffinePower sineCosineSquare (v "p"))]
    conditions := [] }

theorem rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude_holds_real :
    rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude.HoldsForAllExponents .real :=
  affine_magnitude_reduction_holds InterpretationLaws.real AffineMagnitudeLaws.real
    sineCosineSquare "p" (by decide) (by decide)

theorem rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude_holds_complex :
    rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  affine_magnitude_reduction_holds InterpretationLaws.complex AffineMagnitudeLaws.complex
    sineCosineSquare "p" (by decide) (by decide)

theorem rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten_covered_by_variants_real :
    rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten.CoveredByVariants []
      [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E := HeadInterpretation.none (α := ℝ)
    let env : String → ℝ := fun s => if s = "p" then 2⁻¹ else if s = "b" ∨ s = "d" then 1 else 0
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_⟩
    have K := PowerDerivativeLaws.realWithHeads E
    norm_num [CoverageReading.SourceAt, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, evalWithPowers,
      rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten, rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewriting, v, env, K.pow_two, K.pow_neg_one, PowerExtension.realWithHeads, PowerExtension.real]
  · intro E _ env t ⟨_, ht⟩
    exact ⟨rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude, by simp, ⟨by simp [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude], ht⟩⟩

theorem rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten_covered_by_variants_complex :
    rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten.CoveredByVariants []
      [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E := HeadInterpretation.none (α := ℂ)
    let env : String → ℂ := fun s => if s = "p" then 2⁻¹ else if s = "b" ∨ s = "d" then 1 else 0
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_⟩
    have K := PowerDerivativeLaws.complexWithHeads E
    norm_num [CoverageReading.SourceAt, CoverageReading.complex, ConditionHoldsWithPowers, DefinedWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, evalWithPowers,
      rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten, rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewriting, v, env, K.pow_two, K.pow_neg_one, HasValueOffCuts, ConditionHoldsWithPrincipalValues, PowerExtension.complexWithHeads, PowerExtension.complex, PrincipalDomain.complex, Complex.mem_slitPlane_iff, Complex.cpow_neg_one]
    split <;> trivial
  · intro E _ env t ⟨_, ht⟩
    exact ⟨rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude, by simp, ⟨by simp [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude], ht⟩⟩

end OSR.Rubi
