module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 1.2.1.7: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting.conditions rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting.conditions F' rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting.result rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) * ((A + (C * (x) ^ 2))) * h5

theorem rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting.conditions rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting.body rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting] at hc'
  simp only [rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting.heads rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting.heads]) rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting]))

theorem rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting.conditions rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting.conditions F' rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting.result rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" =
      d, env "f" = f, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d + (f * (x) ^ 2))) (q)) * (((A + (B * x)) + (C * (x) ^ 2))) * h5

theorem rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting.conditions rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting.body rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting] at hc'
  simp only [rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting.heads rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting.heads]) rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting]))

theorem rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting.conditions rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting.conditions F' rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting.result rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" =
      f, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d + (f * (x) ^ 2))) (q)) * ((A + (C * (x) ^ 2))) * h5

theorem rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting.conditions rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting.body rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting] at hc'
  simp only [rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting.heads rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting.heads]) rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting]))

theorem rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting.conditions rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting.conditions F' rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting.result rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" =
      d, env "e" = e, env "f" = f, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) *
      (((A + (B * x)) + (C * (x) ^ 2))) * h5

theorem rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting.conditions rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting.body rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting] at hc'
  simp only [rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting.heads rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting.heads]) rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting]))

theorem rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.conditions rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.body F'
      [((.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
        (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.conditions F' rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.result rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" =
      d, env "e" = e, env "f" = f, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : (a * (d)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : d ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : a ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (a * (d)⁻¹) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((a + (b * x)) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have c0 : a ≠ 0 := by simp_all
  have c1 : d ≠ 0 := by simp_all
  have e1 : (d) * ((a + (b * x)) + (c * (x) ^ 2)) = (a) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (rw [e0]; field_simp)
  obtain ⟨d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_proportional_pow_ratio_mul_pow (K := K) hj h1 hz0 c0 c1 e1
  have l := logarithmic_derivative_eq_of_proportional (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((e * 1) + (f * (2 * x ^ 1 * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  obtain ⟨g0, g0'⟩ := L.alg.add (((d + (e * x)) + (f * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) *
      (((A + (B * x)) + (C * (x) ^ 2))) * h5

theorem rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.heads rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.heads], fun E _ => rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < env "a" * (env "d")⁻¹ := by
    obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
    exact q3.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting] at h
      exact h)
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" =
      d, env "e" = e, env "f" = f, env "p" = p, env "q" = q at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (a * (d)⁻¹) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.conditions rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.body rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting] at hc'
  simp only [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting] at hv ⊢
      try grind,
      (hasNonzeroDerivativeNear_trinomial ((env "d")) (b := (env "e")) (c := (env "f")) (by
      slope_values [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting] at hc
      grind) t).congr fun v => by
      slope_values [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.heads rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.heads]) rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting]))

theorem rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.conditions rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.body F'
      [((.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
        (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.conditions F' rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.result rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : (a * (d)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : d ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : a ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (a * (d)⁻¹) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((a + (b * x)) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have c0 : a ≠ 0 := by simp_all
  have c1 : d ≠ 0 := by simp_all
  have e1 : (d) * ((a + (b * x)) + (c * (x) ^ 2)) = (a) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (rw [e0]; field_simp)
  obtain ⟨d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_proportional_pow_ratio_mul_pow (K := K) hj h1 hz0 c0 c1 e1
  have l := logarithmic_derivative_eq_of_proportional (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((e * 1) + (f * (2 * x ^ 1 * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  obtain ⟨g0, g0'⟩ := L.alg.add (((d + (e * x)) + (f * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) *
      ((A + (C * (x) ^ 2))) * h5

theorem rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.heads rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.heads], fun E _ => rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < env "a" * (env "d")⁻¹ := by
    obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
    exact q3.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting] at h
      exact h)
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f, env "p" = p, env "q" = q at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (a * (d)⁻¹) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.conditions rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.body rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting] at hc'
  simp only [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting] at hv ⊢
      try grind,
      (hasNonzeroDerivativeNear_trinomial ((env "d")) (b := (env "e")) (c := (env "f")) (by
      slope_values [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting] at hc
      grind) t).congr fun v => by
      slope_values [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.heads rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.heads]) rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting]))

end OSR.Rubi
