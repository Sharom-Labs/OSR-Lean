module

import Mathlib.Data.String.Basic
import OSR.Toolkit.HalfAngles
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.VariesQuadratic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.ScaledPolynomialCuts
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Root rewriting without coefficient equations -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter

/-- The root ratio does not require the equation on the original rule. -/
def rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients : CalculusRule :=
  { rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting with
    id := "integration.rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients"
    conditions := [.ne (.var "a") (.int 0), .ne (.var "d") (.int 0)]
    description := "Root rewriting with independent coefficients" }

def rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients.heads : List HeadSemantics := []


private theorem rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients.conditions rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b")
        (.pow (.var "a") (.int (-1)))) (.pow (.var "x") (.int 2))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1))))
        (.pow (.var "x") (.int 4)))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients.conditions F' rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients.result rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients, rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc hF ⊢
  slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨ha, hd⟩ := hc
  have e1 : 1 + e * d⁻¹ * x ^ 2 = (d + e * x ^ 2) * d⁻¹ := by
    field_simp
  have e2 : 1 + b * a⁻¹ * x ^ 2 + c * a⁻¹ * x ^ 4 = (a + b * x ^ 2 + c * x ^ 4) * a⁻¹ := by
    field_simp
  rw [e1, e2] at hz ⊢
  obtain ⟨h1, h2⟩ := hz
  have r1 := L.root_of_half _ _ 1 h1 (by norm_num)
  have r2 := L.root_of_half _ _ 1 h2 (by norm_num)
  have n1 := L.root_ne_zero r1 (L.pow.ne_zero _ _ h1)
  have n2 := L.root_ne_zero r2 (L.pow.ne_zero _ _ h2)
  have t1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h1)
  have t2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h2)
  have r3 : I.rootDefined (d + e * x ^ 2) 2 := by grind
  have r4 : I.rootDefined (a + b * x ^ 2 + c * x ^ 4) 2 := by grind
  have n3 := L.root_ne_zero r3 t1
  have n4 := L.root_ne_zero r4 t2
  refine ⟨by grind, by grind, by ring, ?_⟩
  generalize I.root ((d + e * x ^ 2) * d⁻¹) 2 = y1 at *
  generalize I.root ((a + b * x ^ 2 + c * x ^ 4) * a⁻¹) 2 = y2 at *
  generalize I.root (d + e * x ^ 2) 2 = y3 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = y4 at *
  field_simp

private theorem double_normalization_cuts (E : HeadInterpretation ℂ) (F : Expr) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients.conditions F rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients.offCutComplex := by
  refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t _ e he => ?_
  simp only [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients, rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  simp only [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients] at hc
  slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc
  rcases he with rfl | rfl
  · have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" w) ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2))))) = 1 + (env "e" * (env "d")⁻¹) * w ^ 2 := by
      slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]
    refine ⟨.of_forall fun w => ?_, ?_⟩
    · slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]; grind
    · simp only [heq]
      exact normalized_monomial_varies_or_off_cut (HasNonzeroDerivativeNear.sq t)
  · have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" w) ((.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.var "x") (.int 4))))) = 1 + ((env "b" * (env "a")⁻¹) * w ^ 2 + (env "c" * (env "a")⁻¹) * (w ^ 2) ^ 2) := by
      slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]; ring
    refine ⟨.of_forall fun w => ?_, ?_⟩
    · slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]; grind
    · simp only [heq]
      exact normalized_quadratic_varies_or_off_cut (HasNonzeroDerivativeNear.sq t)
        (.of_forall fun w => (hasDerivAt_pow 2 w).differentiableAt)


theorem rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients.heads rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients.heads]) (fun E => double_normalization_cuts E _) (.inl rfl)
    fun E => rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients, rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]))

/-- The root ratio does not require the equation on the original rule. -/
def rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients : CalculusRule :=
  { rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting with
    id := "integration.rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients"
    conditions := [.ne (.var "a") (.int 0), .ne (.var "d") (.int 0)]
    description := "Root rewriting with independent coefficients" }

def rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients.heads : List HeadSemantics := []


private theorem rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients.conditions rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b")
        (.pow (.var "a") (.int (-1)))) (.pow (.var "x") (.int 2))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1))))
        (.pow (.var "x") (.int 4)))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients.conditions F' rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients.result rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients, rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting] at hc hF ⊢
  slope_values [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨ha, hd⟩ := hc
  have e1 : 1 + e * d⁻¹ * x ^ 2 = (d + e * x ^ 2) * d⁻¹ := by
    field_simp
  have e2 : 1 + b * a⁻¹ * x ^ 2 + c * a⁻¹ * x ^ 4 = (a + b * x ^ 2 + c * x ^ 4) * a⁻¹ := by
    field_simp
  rw [e1, e2] at hz ⊢
  obtain ⟨h1, h2⟩ := hz
  have r1 := L.root_of_half _ _ 1 h1 (by norm_num)
  have r2 := L.root_of_half _ _ 1 h2 (by norm_num)
  have n1 := L.root_ne_zero r1 (L.pow.ne_zero _ _ h1)
  have n2 := L.root_ne_zero r2 (L.pow.ne_zero _ _ h2)
  have t1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h1)
  have t2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h2)
  have r3 : I.rootDefined (d + e * x ^ 2) 2 := by grind
  have r4 : I.rootDefined (a + b * x ^ 2 + c * x ^ 4) 2 := by grind
  have n3 := L.root_ne_zero r3 t1
  have n4 := L.root_ne_zero r4 t2
  refine ⟨by grind, by grind, by ring, ?_⟩
  generalize I.root ((d + e * x ^ 2) * d⁻¹) 2 = y1 at *
  generalize I.root ((a + b * x ^ 2 + c * x ^ 4) * a⁻¹) 2 = y2 at *
  generalize I.root (d + e * x ^ 2) 2 = y3 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = y4 at *
  field_simp

theorem rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients.heads rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients.heads]) (fun E => double_normalization_cuts E _) (.inl rfl)
    fun E => rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients, rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting]))

def doubleNormalizationSample : String → ℂ
  | "e" => 0
  | "b" => -1
  | _ => 1

/-- The original equation fails, but the input and all new bases are defined. -/
private theorem root_rewriting_103_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := doubleNormalizationSample
    let r := rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions.head! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients, rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [doubleNormalizationSample, PowerExtension.complexWithHeads, Complex.slitPlane,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff]

/-- The original equation fails, but the input and all new bases are defined. -/
private theorem root_rewriting_107_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := doubleNormalizationSample
    let r := rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.conditions.head! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients, rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [doubleNormalizationSample, PowerExtension.complexWithHeads, Complex.slitPlane,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff]

def doubleNormalizationQuadraticBase : Expr :=
  .app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))

def doubleNormalizationQuarticBase : Expr :=
  .app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
    (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))

def doubleNormalizationAbsRoot (v : String) : Expr := .app2 .root (.app1 .abs (.var v)) (.int 2)

def doubleNormalizationNormalizedRoot (base : Expr) (v : String) : Expr :=
  .app2 .root (.app2 .mul base (.pow (.app1 .abs (.var v)) (.int (-1)))) (.int 2)

/-- A nonnegative base stays in the real square-root domain when divided by
an absolute coefficient, including when the base itself is zero. -/
private theorem sqrt_normalized (u k : ℝ) (hu : 0 ≤ u) (hk : k ≠ 0) :
    0 < Real.sqrt |k| ∧ 0 ≤ u * |k|⁻¹ ∧ Real.sqrt (u * |k|⁻¹) = Real.sqrt u * (Real.sqrt |k|)⁻¹ := by
  refine ⟨Real.sqrt_pos.2 (abs_pos.2 hk), mul_nonneg hu (inv_nonneg.mpr (abs_nonneg k)), ?_⟩
  rw [Real.sqrt_mul hu, Real.sqrt_inv]


/-- Real normalization by the absolute coefficients. No equation relates the two bases. -/
def rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteNormalizers : CalculusRule :=
  { rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients with
    id := "integration.rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteNormalizers"
    result := .app2 .mul (.pow (.app2 .mul (doubleNormalizationAbsRoot "d") (doubleNormalizationAbsRoot "a")) (.int (-1))) (.var "I1")
    integrals := [("I1", (.pow (.app2 .mul (doubleNormalizationNormalizedRoot doubleNormalizationQuadraticBase "d") (doubleNormalizationNormalizedRoot doubleNormalizationQuarticBase "a")) (.int (-1))))]
    offCutComplex := []
    description := "Real root normalization by absolute coefficients" }

def rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteNormalizers.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteNormalizers_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteNormalizers.heads rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteNormalizers .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteNormalizers.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_) (fun env _ x y _ _ => ?_)
  · simp only [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteNormalizers, rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients, rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting, doubleNormalizationAbsRoot, doubleNormalizationNormalizedRoot, doubleNormalizationQuadraticBase, doubleNormalizationQuarticBase, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    obtain ⟨ha, hd⟩ := hc
    generalize hq : d + e * x ^ 2 = q at *
    generalize ht : a + b * x ^ 2 + c * x ^ 4 = t at *
    simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] at hF ⊢
    have lhs := sqrt_normalized q d hF.1.1 hd
    have rhs := sqrt_normalized t a hF.1.2 ha
    have hn1 := lhs.1.ne'
    have hn2 := rhs.1.ne'
    refine ⟨by grind, by grind, ?_⟩
    field_simp
  · simp only [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteNormalizers, rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients, rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting, doubleNormalizationAbsRoot]
    slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]


/-- Real normalization by the absolute coefficients. No equation relates the two bases. -/
def rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingAbsoluteNormalizers : CalculusRule :=
  { rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients with
    id := "integration.rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingAbsoluteNormalizers"
    result := .app2 .mul (.app2 .mul (doubleNormalizationAbsRoot "a") (.pow (doubleNormalizationAbsRoot "d") (.int (-1)))) (.var "I1")
    integrals := [("I1", (.app2 .mul (doubleNormalizationNormalizedRoot doubleNormalizationQuarticBase "a") (.pow (doubleNormalizationNormalizedRoot doubleNormalizationQuadraticBase "d") (.int (-1)))))]
    offCutComplex := []
    description := "Real root normalization by absolute coefficients" }

def rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingAbsoluteNormalizers.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingAbsoluteNormalizers_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingAbsoluteNormalizers.heads rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingAbsoluteNormalizers .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingAbsoluteNormalizers.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_) (fun env _ x y _ _ => ?_)
  · simp only [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingAbsoluteNormalizers, rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients, rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting, doubleNormalizationAbsRoot, doubleNormalizationNormalizedRoot, doubleNormalizationQuadraticBase, doubleNormalizationQuarticBase, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    obtain ⟨ha, hd⟩ := hc
    generalize hq : d + e * x ^ 2 = q at *
    generalize ht : a + b * x ^ 2 + c * x ^ 4 = t at *
    simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] at hF ⊢
    have lhs := sqrt_normalized q d hF.2.1 hd
    have rhs := sqrt_normalized t a hF.1 ha
    have hn1 := lhs.1.ne'
    have hn2 := rhs.1.ne'
    refine ⟨by grind, by grind, ?_⟩
    field_simp
  · simp only [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingAbsoluteNormalizers, rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients, rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting, doubleNormalizationAbsRoot]
    slope_values [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting]


private def absoluteNormalizationSample103 : String → ℝ
  | "a" | "d" => -1
  | "b" => 0
  | "e" => 2
  | "c" => 2
  | _ => 1

/-- Both constant coefficients are negative and the old equation fails.
The variant applies on the real domain. -/
private theorem absolute_normalization_103_applies_real :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := absoluteNormalizationSample103
    let r := rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteNormalizers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions.head! := by
  dsimp only
  simp only [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteNormalizers, rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingIndependentCoefficients, rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [absoluteNormalizationSample103, PowerExtension.realWithHeads, Real.rpow_neg_one,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff]


private def absoluteNormalizationSample107 : String → ℝ
  | "a" | "d" => -1
  | "b" => 0
  | "e" => 2
  | "c" => 1
  | _ => 1

/-- Both constant coefficients are negative and the old equation fails.
The variant applies even at a zero of the numerator root. -/
private theorem absolute_normalization_107_applies_real :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := absoluteNormalizationSample107
    let r := rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingAbsoluteNormalizers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.conditions.head! := by
  dsimp only
  simp only [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingAbsoluteNormalizers, rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewritingIndependentCoefficients, rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [absoluteNormalizationSample107, PowerExtension.realWithHeads, Real.rpow_neg_one,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff]


end OSR.Rubi
