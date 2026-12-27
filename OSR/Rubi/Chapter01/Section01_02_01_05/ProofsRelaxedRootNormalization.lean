module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.ScaledPolynomialCuts
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Root normalizations with independent coefficients -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter

/-- The normalized base may have zero nonconstant coefficient. The equation linking coefficients is not used in the root ratio. -/
def rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients : CalculusRule :=
  { rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewriting with
    id := "integration.rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients"
    conditions := [.ne (.var "a") (.int 0)]
    description := "Root normalization with independent coefficients" }

def rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients.heads : List HeadSemantics := []

private theorem rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients.conditions rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients.conditions F' rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients.result rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients, rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewriting] at hc hF ⊢
  slope_values [rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env "h" = h at *
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (c * (x) ^ 2)) = (a) * ((1 + ((c * (x) ^ 2) * (a)⁻¹))) := by
    grind
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (c * (x) ^ 2)) (1 * (3)⁻¹) := L.powDefined_of_int_or_powDefined u0 hF.1
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((1 + ((c * (x) ^ 2) * (a)⁻¹))) ((1 * (3)⁻¹)) *
      (P.pow ((a + (c * (x) ^ 2))) ((1 * (3)⁻¹)))⁻¹ * (P.pow ((1 + ((c * (x) ^ 2) * (a)⁻¹)))
      ((1 * (3)⁻¹)))⁻¹ = (P.pow ((a + (c * (x) ^ 2))) ((1 * (3)⁻¹)))⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ b0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (c * (2 * x ^ 1 * 1))) (v' := ((c * (2 * x ^ 1 * 1)) * (a)⁻¹)) u0 v0
      e0 (by
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (-(1 * (3)⁻¹)) * l
  · simp only [mul_inv]
    linear_combination ((g + (h * x))) * ((d + (f * (x) ^ 2)))⁻¹ * h5

private theorem rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients_cuts (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients.conditions rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients.body rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients.offCutComplex := by
  refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t _ e he => ?_
  simp only [rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients, rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewriting, List.mem_singleton] at he
  subst e
  simp only [rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients] at hc
  slope_values [rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewriting] at hc
  have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" w) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) = 1 + (env "c" * (env "a")⁻¹) * w ^ 2 := by
    slope_values [rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewriting]; ring
  refine ⟨.of_forall fun w => ?_, ?_⟩
  · slope_values [rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewriting]
    exact hc
  · simp only [heq]
    exact normalized_monomial_varies_or_off_cut (HasNonzeroDerivativeNear.sq t)

theorem rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients.heads rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients.heads]) rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients_cuts (.inl rfl)
    fun E => rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients, rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewriting]))

private noncomputable def rootNormalizationSample022 : String → ℂ
  | "c" => 0
  | _ => 1

/-- The equation is false at this point, but the input and normalized base have values.
This includes the previously excluded constant-base case. -/
private theorem root_normalization_022_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := rootNormalizationSample022
    let r := rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewriting.conditions.head! ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewriting.conditions[1]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewritingIndependentCoefficients, rubi01_02_01_05Rule022LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialRewriting, List.head!_cons, List.getElem!_cons_succ, List.getElem!_cons_zero,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [rootNormalizationSample022, PowerExtension.complexWithHeads, Complex.slitPlane]

end OSR.Rubi
