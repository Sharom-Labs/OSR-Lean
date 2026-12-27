module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.ScaledPolynomialCuts
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Root normalizations with independent coefficients -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter

/-- The normalized base may have zero nonconstant coefficient. The equation linking coefficients is not used in the root ratio. -/
def rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting with
    id := "integration.rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients"
    conditions := [.ne (.var "a") (.int 0)]
    description := "Root normalization with independent coefficients" }

def rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients.heads : List HeadSemantics := []

private theorem rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients.conditions rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients.conditions F' rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients.result rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc hF ⊢
  slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (c * (x) ^ 4)) = (a) * ((1 + ((c * (x) ^ 4) * (a)⁻¹))) := by
    grind
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (c * (x) ^ 4)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (c * (x) ^ 4))) 2 := by
    tauto
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((1 + ((c * (x) ^ 4) * (a)⁻¹))) 2 * (I.root ((a + (c * (x) ^ 4))) 2)⁻¹ *
      (I.root ((1 + ((c * (x) ^ 4) * (a)⁻¹))) 2)⁻¹ = (I.root ((a + (c * (x) ^ 4))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (c * (4 * x ^ 3 * 1))) (v' := ((c * (4 * x ^ 3 * 1)) * (a)⁻¹)) u0 v0
      e0 (by
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (-2⁻¹) * l
  · linear_combination ((d + (e * (x) ^ 2))) * h5

private theorem rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients_cuts (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients.conditions rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients.body rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients.offCutComplex := by
  refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t _ e he => ?_
  simp only [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting, List.mem_singleton] at he
  subst e
  simp only [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients] at hc
  slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc
  have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" w) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))) (.pow (.var "a") (.int (-1))))) = 1 + (env "c" * (env "a")⁻¹) * w ^ 4 := by
    slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting]; ring
  refine ⟨.of_forall fun w => ?_, ?_⟩
  · slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting]
    exact hc
  · simp only [heq]
    exact normalized_monomial_varies_or_off_cut (hasNonzeroDerivativeNear_fourth_power t)

theorem rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients.heads rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients.heads]) rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients_cuts
      (.inl rfl)
    fun E => rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting]))

private noncomputable def rootNormalizationSample027 : String → ℂ
  | "c" => 0
  | _ => 1

/-- The equation is false at this point, but the input and normalized base have values.
This includes the previously excluded constant-base case. -/
private theorem root_normalization_027_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := rootNormalizationSample027
    let r := rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.conditions.head! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingIndependentCoefficients, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [rootNormalizationSample027, PowerExtension.complexWithHeads, Complex.slitPlane]
  have h : (FieldInterpretation.complex.withHeadInterpretation (HeadInterpretation.none (α := ℂ))).rootDefined 1 2 :=
    rootDefined_complex_of_mem_slitPlane _ (by simp)
  exact ⟨h, .inl ((InterpretationLaws.complexWithHeads _).root_ne_zero h one_ne_zero)⟩

end OSR.Rubi
