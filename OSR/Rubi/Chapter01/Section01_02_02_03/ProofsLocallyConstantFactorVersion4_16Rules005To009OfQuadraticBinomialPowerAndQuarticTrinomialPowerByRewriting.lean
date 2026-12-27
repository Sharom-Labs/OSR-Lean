module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients

@[expose] public section

/-!
# Rubi section 1.2.2.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) p := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (c) * ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (((b * (2)⁻¹) + (c * (x) ^ 2))) ^ 2 := by
      grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (w' := (c * (2 * x ^ 1 * 1))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]))

theorem rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * (x) ^ 2)) = ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) := by
      ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) p := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (1) *
      (((d + (e * (x) ^ 2))) * (((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * (x) ^ 2)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (v' := (e * (2 * x ^ 1 * 1))) (w' := ((c * (2 * x ^ 1 * 1)) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]))

theorem rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) p := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (e ^ 2 * c⁻¹) * ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = ((d + (e * (x) ^ 2))) ^ 2 := by
      grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) p *
      (P.pow ((d + (e * (x) ^ 2))) (2 * p))⁻¹ * P.pow ((d + (e * (x) ^ 2))) (2 * p) = P.pow
      (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (w' := (e * (2 * x ^ 1 * 1))) u0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (q) ((2 * p)) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · rw [g0']; linear_combination (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]))

end OSR.Rubi
