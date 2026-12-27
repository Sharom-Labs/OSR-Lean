module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 1.2.2.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions F' rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.result rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * (x) ^ 2)) = ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) := by
      ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined (a + (c * (x) ^ 4)) p := by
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
  have e0 : (a + (c * (x) ^ 4)) = (1) * (((d + (e * (x) ^ 2))) *
      (((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * (x) ^ 2)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := (c * (4 * x ^ 3 * 1))) (v' := (e * (2 * x ^ 1 * 1)))
      (w' := ((c * (2 * x ^ 1 * 1)) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.body rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads]) rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]))

theorem rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.conditions rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.conditions F' rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.result rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (c * (x) ^ 4)) = (a) * ((1 + ((c * (x) ^ 4) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (c * (x) ^ 4)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (c * (x) ^ 4))) 2 := by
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
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((1 + ((c * (x) ^ 4) * (a)⁻¹))) 2 * (I.root ((a + (c * (x) ^ 4))) 2)⁻¹ *
      (I.root ((1 + ((c * (x) ^ 4) * (a)⁻¹))) 2)⁻¹ = (I.root ((a + (c * (x) ^ 4))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (c * (4 * x ^ 3 * 1))) (v' := ((c * (4 * x ^ 3 * 1)) * (a)⁻¹)) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination ((d + (e * (x) ^ 2))) * h5

theorem rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.heads rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.heads], fun E _ => rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q2
      slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (a + (c * (x) ^ 4)) = (a) * ((1 + ((c * (x) ^ 4) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (c * (x) ^ 4)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.conditions rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.body rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc'
  simp only [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_fourth_power t).const_mul (c := (env "c") * ((env "a"))⁻¹) (by
      slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.heads rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.heads]) rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting]))

end OSR.Rubi
