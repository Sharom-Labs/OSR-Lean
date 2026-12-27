module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCoordinateInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_03_06.ProofsRule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.IntegralCoordinateCut
import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section

/-! # Rewritings with the coordinate cut removed at integral order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
set_option linter.unusedSimpArgs false

/-- The coordinate cut is unnecessary at an integral order of the new coordinate power. -/
def rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower : CalculusRule :=
  { rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions
    offCutComplex := rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.offCutComplex.tail }

noncomputable def rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower.heads : List HeadSemantics := rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads

private theorem rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (Lf : InverseFunctionLawsNearPoint I P)
    (J : PowerIdentities I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower.conditions rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower.conditions F' rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  have L := Lf.toInterpretationLaws
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  have hc : AllConditionsHold I P env rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions := hc.2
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

theorem rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower.heads rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower.heads, rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads]) (fun E => ?_) (.inl rfl) fun E => ?_
  · exact branchCutsAreThin_of_subset (by simp [rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower, rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting])
      (fun env h c hc => h c (by simp [rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower]; tauto)) (rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_branch_cuts_thin_complex E)
  refine rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)
    (restrictedIntegrandHasValueAndPowers_integral_coordinate ?_)
  intro env I P hc x hF z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · refine .inr (.inr ⟨rfl, ?_⟩)
    slope_values [rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower] at hc hF ⊢
    slope_values [rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hc hF ⊢
    exact .inr ⟨by grind, hc.1⟩
  · exact .inl (by simp)

noncomputable def coordinateArctanhEnv (s : String) : ℂ := if s = "a" then 1 / 2 else if s = "c" then -(1 / 4) else 1

theorem rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower_instance :
    IntegralRetainedCutPoint rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.offCutComplex.head! coordinateArctanhEnv := by
  apply integral_retained_cut_point_of_near rfl (by analytic_power_expression)
  rotate_left 1
  · have hB : ContinuousAt (fun z : ℂ => -(1 / 4) + (z ^ 2)⁻¹) (-1) := by
      fun_prop (disch := norm_num)
    have hB' := hB.eventually (Complex.isOpen_slitPlane.mem_nhds (show -(1 / 4) + ((-1 : ℂ) ^ 2)⁻¹ ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff]))
    have hL : Continuous (fun z : ℂ => 1 + (1 / 2) * z) := by fun_prop
    have hR : Continuous (fun z : ℂ => 1 - (1 / 2) * z) := by fun_prop
    have hL' := hL.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (show 1 + (1 / 2) * (-1 : ℂ) ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff]))
    have hR' := hR.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (show 1 - (1 / 2) * (-1 : ℂ) ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [integral_coordinate_sample_near
      (f := fun z => 1 - (z / 2) ^ 2) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re]), hB', hL', hR'] with z ⟨hz, hs⟩ hb hl hr
    integral_cut_point_values [rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower, rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting]
    norm_num [coordinateArctanhEnv, hz, Complex.cpow_natCast, Complex.cpow_intCast, intValue?_eq_some_iff]
    refine ⟨Or.inl ?_, ⟨?_, ?_⟩⟩
    · simpa [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, hz] using hb
    · simpa [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] using hl
    · simpa [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] using hr
  all_goals integral_cut_point_values [rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewritingIntegralXPower, rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting]
  all_goals norm_num [coordinateArctanhEnv, Complex.cpow_natCast, Complex.cpow_intCast, intValue?_eq_some_iff]
  exact ⟨2, by norm_num⟩

end OSR.Rubi
