module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.OffCutComplex
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedLocallyConstantFactor
public import OSR.Toolkit.NoCommonDomain
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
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

/-- `rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients`, with the condition in the older form: the power has a value off the cut only. -/
def rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers : CalculusRule :=
  { rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting with
    id := "integration.rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers"
    conditions := [.or (.ne (.var "b") (.int 0))
      (.defined (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))))]
    description := "Root normalization with independent coefficients" }

def rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.heads : List HeadSemantics := []

private theorem rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.conditions rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.body F'
      [((.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul
        (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))),
        (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.conditions F' rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.result rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting] at hc hF ⊢
  slope_values [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (x) ^ 2)) = ((-1)) * ((((-1) * a) + (((-1) * b) * (x) ^ 2))) := by
    grind
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (b * (x) ^ 2)) (1 * (4)⁻¹) := by
    exact L.powDefined_of_int_or_powDefined u0 hF.1
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((((-1) * a) + (((-1) * b) * (x) ^ 2))) ((1 * (4)⁻¹)) *
      (P.pow ((a + (b * (x) ^ 2))) ((1 * (4)⁻¹)))⁻¹ * (P.pow ((((-1) * a) + (((-1) * b) * (x) ^ 2)))
      ((1 * (4)⁻¹)))⁻¹ = (P.pow ((a + (b * (x) ^ 2))) ((1 * (4)⁻¹)))⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ b0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * (2 * x ^ 1 * 1))) (v' := (((-1) * b) * (2 * x ^ 1 * 1))) u0 v0
      e0 (by
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (-(1 * (4)⁻¹)) * l
  · simp only [mul_inv]
    linear_combination (1) * ((c + (d * x)))⁻¹ * h5

private theorem rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers_cuts (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.conditions rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.body rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.offCutComplex := by
  refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t _ e he => ?_
  simp only [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting, List.mem_singleton] at he
  subst e
  simp only [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers] at hc
  slope_values [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting] at hc
  have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" w) (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))) = (-1 : ℂ) * env "a" + (-1 * env "b") * w ^ 2 := by
    slope_values [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting]
  refine ⟨.of_forall fun w => ?_, ?_⟩
  · slope_values [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting]
  · simp only [heq]
    apply varies_or_off_cut_of_const_add_mul (HasNonzeroDerivativeNear.sq t)
    rcases hc with hb | hd
    · exact .inl (mul_ne_zero (by norm_num) hb)
    · change DefinedWithPowers _ _ _ _ at hd
      read_rule at hd
      have hexp : (1 : ℂ) * (PowerExtension.complexWithHeads E).pow 4 (-1) = 1 * 4⁻¹ := by
        simp [PowerExtension.complexWithHeads, Complex.cpow_neg_one]
      rw [hexp] at hd
      have hn : ∀ j : ℤ, (1 : ℂ) * 4⁻¹ ≠ j := not_integer 1 4 (by decide) (by norm_num)
      rcases hd.2 with ⟨j, hj, _⟩ | (h | ⟨_, j, hj⟩)
      · exact (hn j (((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hj)).elim
      · exact .inr h
      · exact (hn j hj).elim

theorem rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers_holds_complex : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.heads rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.heads]) rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers_cuts (.inl rfl)
    fun E => rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting]))

private noncomputable def rootNormalizationSample051 : String → ℂ
  | "a" => Complex.I
  | "b" => 0
  | _ => 1

/-- The equation is false at this point, but the input and normalized base have values.
This includes the previously excluded constant-base case. -/
private theorem root_normalization_051_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := rootNormalizationSample051
    let r := rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting.conditions.head! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [rootNormalizationSample051, PowerExtension.complexWithHeads, Complex.slitPlane]

/-- The normalized base may have zero nonconstant coefficient. The equation linking coefficients is not used in the root ratio. -/
def rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients : CalculusRule :=
  { rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting with
    id := "integration.rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients"
    conditions := [.ne (.var "a") (.int 0)]
    description := "Root normalization with independent coefficients" }

def rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients.heads : List HeadSemantics := []

private theorem rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients.conditions rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients.conditions F' rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients.result rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients, rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting] at hc hF ⊢
  slope_values [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (c * (x) ^ 2)) = (a) * ((1 + ((c * (x) ^ 2) * (a)⁻¹))) := by
    grind
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (c * (x) ^ 2)) (1 * (3)⁻¹) := by
    exact L.powDefined_of_int_or_powDefined u0 hF.1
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
    linear_combination (1) * ((d + (e * x)))⁻¹ * h5

private theorem rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients_cuts (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients.conditions rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients.body rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients.offCutComplex := by
  refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t _ e he => ?_
  simp only [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients, rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting, List.mem_singleton] at he
  subst e
  simp only [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients] at hc
  slope_values [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting] at hc
  have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" w) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) = 1 + (env "c" * (env "a")⁻¹) * w ^ 2 := by
    slope_values [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting]; ring
  refine ⟨.of_forall fun w => ?_, ?_⟩
  · slope_values [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting]
    exact hc
  · simp only [heq]
    exact normalized_monomial_varies_or_off_cut (HasNonzeroDerivativeNear.sq t)

theorem rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients.heads rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients.heads]) rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients_cuts (.inl rfl)
    fun E => rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients, rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting]))

private noncomputable def rootNormalizationSample054 : String → ℂ
  | "c" => 0
  | _ => 1

/-- The equation is false at this point, but the input and normalized base have values.
This includes the previously excluded constant-base case. -/
private theorem root_normalization_054_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := rootNormalizationSample054
    let r := rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting.conditions.head! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingIndependentCoefficients, rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [rootNormalizationSample054, PowerExtension.complexWithHeads, Complex.slitPlane]

/-- The sign flip admits no common real point, independently of the coefficient conditions. -/
theorem rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients_no_common_real_domain_without_conditions :
    CalculusRule.NoCommonRealDomain [] { rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers with conditions := [] } := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, -⟩ := hO
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting])]; simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting])]; simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting])]; simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting]
  simp only [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting] at hF hR
  simp only [DefinedWithPowers, evalWithPowers, ha, hb, hx, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hR
  have h4 (k : ℤ) : (4 : ℝ)⁻¹ ≠ k := fun h => by
    have h1 : 0 < k := by exact_mod_cast h ▸ (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)
    have h2 : k < 1 := by exact_mod_cast h ▸ (by norm_num : (4 : ℝ)⁻¹ < (1 : ℝ))
    omega
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, h4] at hF hR
  linarith [hF.1, hR.1]

/-- The sign-flipped base may vary or be a constant off its cut. The equation linking coefficients is not used in the root ratio. -/
def rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients : CalculusRule :=
  { rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers with
    id := "integration.rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients"
    conditions := [.or (.ne (.var "b") (.int 0))
      (.offCutComplex (.app2 .mul (.int (-1)) (.var "a")))] }

noncomputable def rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients_no_common_real_domain :
    rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.NoCommonRealDomain rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.heads :=
  .of_no_conditions (r := { rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers with conditions := [] }) rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients_no_common_real_domain_without_conditions rfl (by decide)

theorem rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients_holds_complex :
    rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.heads .complex := .of_off_all_cuts (by decide) <|
  OSR.FractionalPower.holdsOffAllCutsWithHeads_of_constants_off_cut (cs := rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.conditions) (by decide) (by simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.heads])
    rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers_holds_complex

theorem rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun _ => 1
    let x : ℂ := 1 + Complex.I
    (∀ c ∈ rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" x) rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.body := by
  norm_num [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff,
    pow_two, Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, intValue?_eq_some_iff]
  left
  intro hr hi
  refine Complex.cpow_ne_zero_iff.mpr (.inl ?_) (Complex.ext (by simpa using hr) (by simpa using hi))
  norm_num [Complex.ext_iff, Complex.add_re, Complex.mul_re]

end OSR.Rubi
