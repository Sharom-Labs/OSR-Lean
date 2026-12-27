module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.OffCutComplex
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.ScaledPolynomialCuts
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Root rewriting without coefficient equations -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter

/-- `rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients`, with the condition in the older form: the power has a value off the cut only. -/
def rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers : CalculusRule :=
  { rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting with
    id := "integration.rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers"
    conditions := [.or (.ne (.var "c") (.int 0)) (.defined (.pow (.var "b") (.pow (.int 2) (.int (-1)))))]
    description := "Root rewriting with independent coefficients" }

def rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.heads : List HeadSemantics := []


private theorem rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.conditions rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "b")
        (.app2 .mul (.var "c") (.var "x"))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.conditions F' rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.result rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers, rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hc hF ⊢
  slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  have dx0 : P.powDefined x (2)⁻¹ := by grind
  have x0 := L.pow.ne_zero _ _ dx0
  have rx := L.root_of_half _ _ 1 dx0 (by norm_num)
  have a0 : PowerEquals P x (2)⁻¹ (I.root x 2) := ⟨dx0, L.pow_half _ x0⟩
  have na0 := a0.ne_zero L
  have dv00 : P.powDefined ((b + (c * x))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P ((b + (c * x))) ((2)⁻¹) (I.root ((b + (c * x))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have e0 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    ring
  have ru0 : I.rootDefined (((b * x) + (c * (x) ^ 2))) 2 := by grind
  have u0n : ((b * x) + (c * (x) ^ 2)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P (((b * x) + (c * (x) ^ 2))) ((2)⁻¹) (I.root (((b * x) + (c * (x) ^ 2))) 2)
      := ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by ring)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (-2⁻¹ : 𝕜) * l0
  · generalize I.root x 2 = y0 at *
    generalize I.root (b + c * x) 2 = yv0 at *
    generalize I.root (b * x + c * x ^ 2) 2 = yv1 at *
    field_simp


private theorem half_power_off_cut {E : HeadInterpretation ℂ} {z : ℂ}
    (h : (PowerExtension.complexWithHeads E).powDefined z (2⁻¹ : ℂ)) :
    z ∈ Complex.slitPlane := by
  have hn : ∀ j : ℤ, (2⁻¹ : ℂ) ≠ j := by
    simpa using (not_integer 1 2 (by decide) (by norm_num))
  exact h.resolve_right (fun ⟨_, j, hj⟩ => hn j hj)

private theorem rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers_cuts (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.conditions rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.body rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.offCutComplex := by
  refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t _ e he => ?_
  simp only [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers, rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  simp only [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers] at hc
  slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hc
  rcases he with rfl | rfl
  · have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" w) (.var "x") = w := by
      slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting]
    refine ⟨.of_forall fun w => ?_, ?_⟩
    · slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting]
    · simp only [heq]
      exact .inl (HasNonzeroDerivativeNear.var t)
  · have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" w) ((.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))) = env "b" + env "c" * w := by
      slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting]
    refine ⟨.of_forall fun w => ?_, ?_⟩
    · slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting]
    · simp only [heq]
      apply varies_or_off_cut_of_const_add_mul (HasNonzeroDerivativeNear.var t)
      rcases hc with hc | hc
      · exact .inl hc
      · change DefinedWithPowers _ _ _ _ at hc
        read_rule at hc
        have he : (PowerExtension.complexWithHeads E).pow 2 (-1) = (2 : ℂ)⁻¹ := by
          simp [PowerExtension.complexWithHeads, Complex.cpow_neg_one]
        rw [he] at hc
        rcases hc.2 with ⟨j, hj, _⟩ | hp
        · have hn : ∀ j : ℤ, (2⁻¹ : ℂ) ≠ j := by
            simpa using (not_integer 1 2 (by decide) (by norm_num))
          exact (hn j (((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hj)).elim
        · exact .inr (half_power_off_cut (E := E) hp)


theorem rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers_holds_complex : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.heads rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.heads]) rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers_cuts (.inl rfl)
    fun E => rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers, rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting]))

/-- `rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients`, with the condition in the older form: the power has a value off the cut only. -/
def rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting with
    id := "integration.rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers"
    conditions := [.or (.ne (.var "c") (.int 0)) (.defined (.pow (.var "b") (.pow (.int 2) (.int (-1)))))]
    description := "Root rewriting with independent coefficients" }

def rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.heads : List HeadSemantics := []


theorem rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers_holds_complex : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.heads rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers .complex :=
  rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers_holds_complex


private def rootSplitSample : String → ℂ
  | "c" => 0
  | "m" => 2
  | _ => 1

/-- The original equation fails, but the input and all new bases are defined. -/
private theorem root_rewriting_077_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := rootSplitSample
    let r := rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.conditions.head! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers, rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [rootSplitSample, PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff]

/-- The original equation fails, but the input and all new bases are defined. -/
private theorem root_rewriting_088_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := rootSplitSample
    let r := rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting.conditions.head! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers, rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [rootSplitSample, PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff]

/-- The root ratio does not require the equation on the original rule. -/
def rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients : CalculusRule :=
  { rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers with
    id := "integration.rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients"
    conditions := [.or (.ne (.var "c") (.int 0)) (.offCutComplex (.var "b"))] }

noncomputable def rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients_holds_complex :
    rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.heads .complex := .of_off_all_cuts (by decide) <|
  OSR.FractionalPower.holdsOffAllCutsWithHeads_of_constants_off_cut (cs := rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.conditions) (by decide) (by simp [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.heads])
    rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers_holds_complex

/-- The root ratio does not require the equation on the original rule. -/
def rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers with
    id := "integration.rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients"
    conditions := [.or (.ne (.var "c") (.int 0)) (.offCutComplex (.var "b"))] }

noncomputable def rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients_holds_complex :
    rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.heads .complex := .of_off_all_cuts (by decide) <|
  OSR.FractionalPower.holdsOffAllCutsWithHeads_of_constants_off_cut (cs := rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.conditions) (by decide) (by simp [rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers.heads])
    rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingIndependentCoefficients.withDefinedPowers_holds_complex

end OSR.Rubi
