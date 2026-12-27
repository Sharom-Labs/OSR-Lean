module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedLocallyConstantFactor
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-! # Rubi section 7.3.6: rule 39 over ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (Lf : InverseFunctionLawsNearPoint I P)
    (J : PowerIdentities I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions F' rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  have L := Lf.toInterpretationLaws
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hc hF hz ⊢
  obtain ⟨C, X⟩ := conjugatePowers_arctanh Lf J hF.2
  have eZ : 1 + -(env "a" * x) ^ 2 = 1 + -1 * env "a" ^ 2 * x ^ 2 := by ring
  have hk := C.pow_product_mul_quotient_eq_mul_left_pow L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + -(env "n" * 2⁻¹)) (s := env "n") rfl (by ring)
  have hn := L.pow_neg (C.prod (env "p" + -(env "n" * 2⁻¹))).1
  rw [show -(env "p" + -(env "n" * 2⁻¹)) = env "n" * 2⁻¹ + -1 * env "p" by ring] at hn
  have hr := L.pow_neg_defined (C.prod (env "p" + -(env "n" * 2⁻¹))).1
  rw [show -(env "p" + -(env "n" * 2⁻¹)) = env "n" * 2⁻¹ + -1 * env "p" by ring] at hr
  have hr0 := L.pow_ne (C.prod (env "p" + -(env "n" * 2⁻¹))).1
  have hs := C.left (env "n")
  replace X := X (env "n")
  rw [← X] at hk
  clear X C
  rw [eZ] at hk hn hr hr0
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q2⟩ := hc
  have a0 : PowerEquals P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((1 + (((-1) * (a) ^ 2) * (x) ^ 2))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + (((-1) * (a) ^ 2) * (x) ^ 2))) (p)
      (P.pow ((1 + (((-1) * (a) ^ 2) * (x) ^ 2))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (c + (d * ((x) ^ 2)⁻¹)) = (d) * (x ^ 2)⁻¹ * ((1 + (((-1) * (a) ^ 2) * (x) ^ 2))) := by
    generalize P.pow x ((2 * p)) = y0 at *
    grind
  have u00 : PowerEquals P ((c + (d * ((x) ^ 2)⁻¹))) (p) (P.pow ((c + (d * ((x) ^ 2)⁻¹))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * ((-1) * ((x) ^ 2) ^ (-2 : ℤ) * (2 * x ^ 1 * 1)))) * ((c + (d * ((x) ^ 2)⁻¹)))⁻¹ =
      ((-2)) * x⁻¹ + ((((-1) * (a) ^ 2) * (2 * x ^ 1 * 1))) * ((1 + (((-1) * (a) ^ 2) * (x) ^ 2)))⁻¹
      := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    generalize P.pow x ((2 * p)) = y0 at *
    field_simp
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * ((x) ^ 2)⁻¹)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (1 + (((-1) * (a) ^ 2) * (x) ^ 2)) = v0b at *
    generalize P.pow x ((2 * p)) = y0 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    rw [hn]
    generalize P.pow v0b (p + -(n * 2⁻¹)) = R at *
    generalize P.pow (1 + a * x) n = S at *
    field_simp
    linear_combination -I.ext.fn "u" [x] * hk

theorem rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hc'
  simp only [rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hv ⊢,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((-1) * ((env "a")) ^ 2)) (by grind)).const_add (1)).congr fun
        v => by
      slope_values [rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads]) rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting]))

end OSR.Rubi
