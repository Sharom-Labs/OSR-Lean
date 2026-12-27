module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_07.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients

@[expose] public section

/-!
# Rubi section 1.2.1.7: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.conditions rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.result rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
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
  · linear_combination (P.pow ((d + (e * x))) (m)) * (I.ext.fn "Pq" [x]) * h5

theorem rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.conditions rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.body rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_07Rule007LinearPowerTimesPolynomialTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.conditions rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.result rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (1) * (((d + (e * x))) *
      (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * x)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (v' := (e * 1))
      (w' := ((c * 1) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * x))) (m) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((d + (e * x))) (m)) * (I.ext.fn "Pq" [x]) * h5

theorem rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.conditions rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.body rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting]))

end OSR.Rubi
