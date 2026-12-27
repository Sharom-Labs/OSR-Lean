module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.ScaledPolynomialCuts
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Binomial normalization independent of the inverse-hyperbolic factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The scale of the untouched inverse-hyperbolic exponential is independent of the binomial. -/
def rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale : CalculusRule :=
  { rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale"
    conditions := [.ne (.var "d") (.int 0)]
    description := "Binomial normalization with independent inverse-hyperbolic scale" }

def rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale.heads : List HeadSemantics := []

private theorem rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale.conditions rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale.body F'
      [((.var "x"), (.var "p")), ((.app2 .add (.int 1) (.app2 .mul
        (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale.conditions F' rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale.result rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale, rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hF ⊢
  slope_values [rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale] at hc
  slope_values [rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  have dz : d ≠ 0 := hc
  have a0 : PowerEquals P x (p) (P.pow x (p)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((1 + ((c * x) * (d)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((c * x) * (d)⁻¹))) (p) (P.pow ((1 + ((c * x) * (d)⁻¹))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (c + (d * (x)⁻¹)) = (d) * x⁻¹ * ((1 + ((c * x) * (d)⁻¹))) := by
    field_simp; ring
  have u00 : PowerEquals P ((c + (d * (x)⁻¹))) (p) (P.pow ((c + (d * (x)⁻¹))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have l0 : ((d * ((-1) * (x) ^ (-2 : ℤ) * 1))) * ((c + (d * (x)⁻¹)))⁻¹ = ((-1)) * x⁻¹ +
      (((c * 1) * (d)⁻¹)) * ((1 + ((c * x) * (d)⁻¹)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    field_simp; ring)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l0
  · generalize P.pow x p = y0 at *
    generalize P.pow (1 + ((c * x) * (d)⁻¹)) p = yv0 at *
    field_simp

private theorem rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale.conditions rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale.body rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale.offCutComplex := by
  refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t _ e he => ?_
  simp only [rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale, rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  slope_values [rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale] at hc
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun w => by slope_values [rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewriting],
      .inl ((HasNonzeroDerivativeNear.var t).congr fun w => by slope_values [rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewriting])⟩
  · refine ⟨.of_forall fun w => by
      slope_values [rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewriting]; exact hc, ?_⟩
    have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" w)
        (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) = 1 + (env "c" * (env "d")⁻¹) * (w) := by
      slope_values [rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewriting]; ring
    simpa only [heq] using normalized_monomial_varies_or_off_cut (b := env "c" * (env "d")⁻¹) (HasNonzeroDerivativeNear.var t)

theorem rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale.heads rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale.heads]) rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale]))

private noncomputable def independentScaleSample012 : String → ℂ
  | "c" => 0
  | "a" => 1 / 2
  | _ => 1

private theorem independent_scale_012_applies_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none (α := ℂ) with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := independentScaleSample012
    let r := rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions[0]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIndependentScale, rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewriting, List.getElem!_cons_zero,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [independentScaleSample012, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

end OSR.Rubi
