module

public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedLocallyConstantFactor
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace SineNormalizedQuotient

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def root (e : Expr) := Expr.app2 .root e (.int 2)
def inv (e : Expr) := Expr.pow e (.int (-1))
def sum := add (.var "c") (.var "d")
def scale := Expr.app1 .abs sum
def sin := Expr.app1 .sin (add (.var "e") (mul (.var "f") (.var "x")))
def aff (u v : String) := add (.var u) (mul (.var v) sin)
def normalized := mul (aff "a" "b") (root (mul (aff "c" "d") (inv scale)))
def diffSq (u v : String) := add (.pow (.var u) (.int 2)) (mul (.int (-1)) (.pow (.var v) (.int 2)))
def selectors : List Condition := [
  .ne (add (mul (.var "b") (.var "c")) (mul (mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
  .ne (add (mul (.var "b") (.var "c")) (mul (.int (-1)) (mul (.var "a") (.var "d")))) (.int 0),
  .ne (diffSq "a" "b") (.int 0), .ne (diffSq "c" "d") (.int 0), .ge (.int 0) sum]

end SineNormalizedQuotient

open SineNormalizedQuotient

/-- Normalize the real radicand by the absolute value of the scale. -/
def rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingWithAbsoluteNormalization : CalculusRule :=
  { rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting with
    id := "integration.rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingWithAbsoluteNormalization"
    conditions := [.ne SineNormalizedQuotient.sum (.int 0)]
    result := mul (inv (root scale)) (.var "osrIntegral1")
    integrals := [("osrIntegral1", inv normalized)]
    offCutComplex := [] }

theorem rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingWithAbsoluteNormalization_holds_real :
    rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingWithAbsoluteNormalization.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  simp [rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingWithAbsoluteNormalization, rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, SineNormalizedQuotient.mul, SineNormalizedQuotient.add, SineNormalizedQuotient.root,
    SineNormalizedQuotient.inv, SineNormalizedQuotient.scale, SineNormalizedQuotient.sum, SineNormalizedQuotient.normalized, aff, sin,
    Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.productExpression, Toolkit.variableExpression,
    Toolkit.integerExpression, Toolkit.rootExpression, FieldInterpretation.real] at hc hF ⊢
  generalize env "c" + env "d" = v at *
  generalize env "c" + env "d" * Real.sin (env "e" + env "f" * t) = u at *
  refine ⟨⟨⟨hc, hF.1.1, mul_nonneg hF.1.2 (inv_nonneg.mpr (abs_nonneg _))⟩, hF.2.1, hF.2.2, hc⟩,
    ⟨hF.1.1, hc⟩, ?_⟩
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (abs_pos.mpr hc)), one_mul]

/-- The determinant, the two discriminants and the nonpositive scale are the written tests. -/
def rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted : CalculusRule :=
  { rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting with
    id := "integration.rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted"
    conditions := SineNormalizedQuotient.selectors }

theorem rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted_covered_by_variants_real :
    rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted.CoveredByVariants [] [rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingWithAbsoluteNormalization] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E := HeadInterpretation.none (α := ℝ)
    have K := PowerDerivativeLaws.realWithHeads E
    let env : String → ℝ := fun k => if k = "a" ∨ k = "c" then 1 else if k = "d" then -2 else 0
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_⟩
    norm_num [CoverageReading.SourceAt, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted, rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting, SineNormalizedQuotient.selectors, diffSq,
      SineNormalizedQuotient.sum, SineNormalizedQuotient.add, SineNormalizedQuotient.mul, K.pow_two,
      Toolkit.sumExpression, Toolkit.productExpression, Toolkit.powerExpression, Toolkit.rootExpression,
      Toolkit.variableExpression, Toolkit.integerExpression, root_two_eq_sqrt_withHeadInterpretation, intValue_real_neg_one,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, env, intValue_real_two]
  · intro E _ env t ⟨hc, ht⟩
    have K := PowerDerivativeLaws.realWithHeads E
    simp [rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      SineNormalizedQuotient.selectors, diffSq, SineNormalizedQuotient.sum, SineNormalizedQuotient.add,
      SineNormalizedQuotient.mul, K.pow_two] at hc
    have hv : env "c" + env "d" ≠ 0 := by
      intro h
      apply hc.2.2.1
      linear_combination (env "c" - env "d") * h
    refine ⟨rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingWithAbsoluteNormalization, by simp, ?_, ht⟩
    simpa [rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingWithAbsoluteNormalization, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      SineNormalizedQuotient.sum, SineNormalizedQuotient.add] using hv

private def sineSample (k : String) : ℝ := if k = "a" ∨ k = "c" then 1 else if k = "d" then -2 else 0

def rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted.heads : List HeadSemantics := []

/-- The source radicals are positive, but the written residual takes the root of a negative base. -/
theorem rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted_not_holds_real : ¬ rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted.heads .real := by
  intro H
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ H.1
  have hp := H.2 E hE
  let r := rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl sineSample 0 ?_ ?_
    (r.integrals.head!) (by simp [r, rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted, rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting]) ?_ hp
  · intro c hc
    simp only [r, rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted, SineNormalizedQuotient.selectors, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      real_defined [SineNormalizedQuotient.add, SineNormalizedQuotient.mul, SineNormalizedQuotient.diffSq, SineNormalizedQuotient.sum, rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted, rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting, sineSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue_real_neg_one, intValue_real_two, Real.rpow_two]
  · refine .of_forall fun x => ?_
    real_defined [r, rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted, rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting, sineSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue_real_neg_one, intValue_real_two, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  · real_defined [r, rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewritingAsPrinted, rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting, sineSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue_real_neg_one, intValue_real_two, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]

end OSR.Rubi
