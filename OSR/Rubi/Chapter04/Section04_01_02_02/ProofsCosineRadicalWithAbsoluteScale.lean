module

public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedLocallyConstantFactor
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

namespace TrigAbsoluteDenominator

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def root (e : Expr) := Expr.app2 .root e (.int 2)
def inv (e : Expr) := Expr.pow e (.int (-1))
def phase := add (.var "e") (mul (.var "f") (.var "x"))
def sin := Expr.app1 .sin phase
def cos := Expr.app1 .cos phase
def weight := add (.var "a") (mul (.var "b") sin)
def normalized (numerator trig : Expr) := mul (root numerator) (inv (mul (root (.app1 .abs trig)) weight))
def scale (z : String) := inv (root (.app1 .abs (.var z)))
def selector : Condition := .ne (add (.pow (.var "a") (.int 2)) (mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)

private theorem abs_sqrt_product {l u : ℝ} (h : 0 ≤ l * u) : √(l * u) = √|l| * √|u| := by
  rw [← abs_of_nonneg h, abs_mul, Real.sqrt_mul (abs_nonneg l)]

end TrigAbsoluteDenominator

open TrigAbsoluteDenominator

/-- Extract the absolute scale from the denominator without requiring an unscaled trigonometric root. -/
def rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingWithAbsoluteScale : CalculusRule :=
  { rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting with
    id := "integration.rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingWithAbsoluteScale"
    conditions := [.ne (.var "g") (.int 0)]
    result := mul (scale "g") (.var "osrIntegral1")
    integrals := [("osrIntegral1", normalized (mul (.var "d") sin) cos)]
    offCutComplex := [] }

theorem rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingWithAbsoluteScale_holds_real : rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingWithAbsoluteScale.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ t hF => ?_
  simp [rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingWithAbsoluteScale, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    normalized, scale, TrigAbsoluteDenominator.mul, TrigAbsoluteDenominator.add, TrigAbsoluteDenominator.root,
    TrigAbsoluteDenominator.inv, phase, sin, cos, weight,
    Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.productExpression, Toolkit.variableExpression,
    Toolkit.integerExpression, Toolkit.rootExpression, FieldInterpretation.real] at hF ⊢
  have hprod : env "g" * Real.cos (env "e" + env "f" * t) ≠ 0 := fun hz => hF.2.2.1 (by simp [hz])
  refine ⟨⟨hF.1, hF.2.1.1, right_ne_zero_of_mul hprod, hF.2.2.2⟩,
    ⟨hF.2.1.1, left_ne_zero_of_mul hprod⟩, ?_⟩
  rw [abs_sqrt_product hF.2.1.2, mul_inv]
  ring

/-- The printed matcher only tests the sine coefficients. -/
def rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted : CalculusRule :=
  { rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting with
    id := "integration.rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted"
    conditions := [selector] }

theorem rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted_covered_by_variants_real :
    rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted.CoveredByVariants [] [rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingWithAbsoluteScale] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E := HeadInterpretation.none (α := ℝ)
    have K := PowerDerivativeLaws.realWithHeads E
    let env : String → ℝ := fun k => if k = "a" ∨ k = "d" then 1 else if k = "g" then -1 else if k = "e" then Real.pi - Real.pi / 6 else 0
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_⟩
    norm_num [CoverageReading.SourceAt, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting, selector,
      TrigAbsoluteDenominator.add, TrigAbsoluteDenominator.mul, K.pow_two, env,
      Toolkit.sumExpression, Toolkit.productExpression, Toolkit.powerExpression, Toolkit.rootExpression,
      Toolkit.variableExpression, Toolkit.integerExpression,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      root_two_eq_sqrt_withHeadInterpretation, intValue_real_neg_one, intValue_real_two, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
    positivity
  · intro E _ env t ⟨_, ht⟩
    refine ⟨rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingWithAbsoluteScale, by simp, ?_, ht⟩
    have hv := ht.self_of_nhds
    intro c hc
    simp only [rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingWithAbsoluteScale,
      List.mem_singleton] at hc
    subst c
    simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    intro hg
    norm_num [CoverageReading.real, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted,
      rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting, DefinedWithPowers, evalWithPowers,
      Toolkit.productExpression, Toolkit.sumExpression, Toolkit.variableExpression, Toolkit.integerExpression,
      Toolkit.powerExpression, Toolkit.rootExpression, hg, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation,
      intValue_real_neg_one, intValue_real_two] at hv
    exact (PowerDerivativeLaws.realWithHeads E).ne_zero _ _ hv.2 rfl

private def cosineSample (k : String) : ℝ := if k = "a" ∨ k = "d" then 1 else if k = "g" then -1 else if k = "e" then Real.pi - Real.pi / 6 else 0

def rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted.heads : List HeadSemantics := []

/-- The source radicals are positive, but the written residual takes the root of a negative base. -/
theorem rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted_not_holds_real : ¬ rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted.heads .real := by
  intro H
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ H.1
  have hp := H.2 E hE
  let r := rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl cosineSample 0 ?_ ?_
    (r.integrals.head!) (by simp [r, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting]) ?_ hp
  · intro c hc
    simp only [r, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted, TrigAbsoluteDenominator.selector, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl;
      real_defined [TrigAbsoluteDenominator.add, TrigAbsoluteDenominator.mul, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting, cosineSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue_real_neg_one, intValue_real_two, Real.rpow_two]
  · refine .of_forall fun x => ?_
    real_defined [r, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting, cosineSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue_real_neg_one, intValue_real_two, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  · real_defined [r, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewritingAsPrinted, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting, cosineSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue_real_neg_one, intValue_real_two, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]

end OSR.Rubi
