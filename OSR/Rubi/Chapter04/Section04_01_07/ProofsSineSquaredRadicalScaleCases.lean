module

public import OSR.Rubi.Chapter04.Section04_01_07.StatedLocallyConstantFactor
public import OSR.Toolkit.PositiveRadicalNormalization
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealRootSigns

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.PositiveRadicalNormalization

def sineSquaredNormalizationRadicand : Expr :=
  .app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e")
    (.app2 .mul (.var "f") (.var "x")))) (.int 2)))

/-- Only the nonpositive-intercept test is printed. -/
def rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsWritten : CalculusRule :=
  { rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting with
    id := "integration.rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsWritten"
    conditions := [.ge (.int 0) (.var "a")] }

def sineSquaredScaleRule (scaleVariable : String) : CalculusRule :=
  normalized rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting [] scaleVariable .squareRoot
    (.right (.int 1) (.reciprocal .hole)) sineSquaredNormalizationRadicand

/-- Normalize by the magnitude of the nonzero intercept. -/
def rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingWithInterceptScale : CalculusRule :=
  { rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting with
    id := "integration.rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingWithInterceptScale"
    conditions := [.ne (.var "a") (.int 0)]
    result := (sineSquaredScaleRule "a").result
    integrals := (sineSquaredScaleRule "a").integrals
    excluded := []
    offCutReal := []
    offCutComplex := [] }

/-- At a zero intercept, the nonzero sine coefficient can supply the scale instead. -/
def rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingWithSineScale : CalculusRule :=
  { rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting with
    id := "integration.rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingWithSineScale"
    conditions := [.ne (.var "b") (.int 0)]
    result := (sineSquaredScaleRule "b").result
    integrals := (sineSquaredScaleRule "b").integrals
    excluded := []
    offCutReal := []
    offCutComplex := [] }

theorem rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingWithInterceptScale_holds_real :
    rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingWithInterceptScale.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| normalized_holds_real
    (r := rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting) (a := "a") (cs := [.ne (.var "a") (.int 0)])
    (R := .squareRoot) (C := .right (.int 1) (.reciprocal .hole)) (F := sineSquaredNormalizationRadicand)
    (by decide) (by decide) (by simp) (by decide) rfl

theorem rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingWithSineScale_holds_real :
    rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingWithSineScale.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| normalized_holds_real
    (r := rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting) (a := "b") (cs := [.ne (.var "b") (.int 0)])
    (R := .squareRoot) (C := .right (.int 1) (.reciprocal .hole)) (F := sineSquaredNormalizationRadicand)
    (by decide) (by decide) (by simp) (by decide) rfl

theorem rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsWritten_covered_by_variants_real :
    rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsWritten.CoveredByVariants []
      [rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingWithInterceptScale,
       rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingWithSineScale] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E := HeadInterpretation.none (α := ℝ)
    let env : String → ℝ := fun s => if s = "b" then 1 else if s = "e" then Real.pi / 2 else 0
    have K := PowerDerivativeLaws.realWithHeads E
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_⟩
    norm_num [CoverageReading.SourceAt, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsWritten, rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting, env,
      Toolkit.productExpression, powerExpression, Toolkit.sumExpression, rootExpression, variableExpression,
      integerExpression, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, root_two_eq_sqrt_withHeadInterpretation, intValue_real_neg_one, intValue_real_two]
  · intro E _ env t ⟨_, ht⟩
    apply (eq_or_ne (env "a") 0).elim
    · intro ha
      have hb : env "b" ≠ 0 := by
        intro hb
        have hv := ht.self_of_nhds
        norm_num [CoverageReading.real, DefinedWithPowers, evalWithPowers,
          rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsWritten, rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting, Toolkit.productExpression, powerExpression, Toolkit.sumExpression, rootExpression,
          variableExpression, integerExpression, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
          root_two_eq_sqrt_withHeadInterpretation, intValue_real_neg_one, intValue_real_two, ha, hb] at hv
        rcases hv with h | ⟨h, _⟩
        · exact (lt_irrefl _ h)
        · exact h rfl
      exact ⟨rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingWithSineScale, by simp, by
        simpa [CoverageReading.real, rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingWithSineScale, normalized, ConditionHoldsWithPowers,
          DefinedWithPowers, evalWithPowers] using hb, ht⟩
    · intro ha
      exact ⟨rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingWithInterceptScale, by simp, by
        simpa [CoverageReading.real, rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingWithInterceptScale, normalized, ConditionHoldsWithPowers,
          DefinedWithPowers, evalWithPowers] using ha, ht⟩

end OSR.Rubi
