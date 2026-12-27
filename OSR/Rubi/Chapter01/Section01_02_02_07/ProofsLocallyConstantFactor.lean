module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients

@[expose] public section

/-!
# Rubi section 1.2.2.7: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc hF hz ⊢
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
  · rw [g0']; linear_combination (I.ext.fn "Px" [x]) * (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]))

theorem rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions F' rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.result rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hc hF hz ⊢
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
  · rw [g0']; linear_combination (I.ext.fn "Px" [x]) * (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.body rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads]) rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]))

theorem rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.body F'
      [((.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))),
        (.pow (.int 2) (.int (-1)))), ((.app2 .add (.app2 .mul (.var "a")
        (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c")
        (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1))))), (.pow (.int 2) (.int (-1))))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions F' rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.result rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have dv00 : P.powDefined ((A + (B * (x) ^ 2))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P ((A + (B * (x) ^ 2))) ((2)⁻¹) (I.root ((A + (B * (x) ^ 2))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerEquals P (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹)
      (I.root (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) 2) := ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have g_A : A ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_B : B ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = ((A + (B * (x) ^ 2))) *
      (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) := by
    first
      | done
      | linear_combination (norm := (field_simp; ring1)) (((-1) * x ^ 2) * ((A * B))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) 2 := by grind
  have u0n : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) ((2)⁻¹)
      (I.root (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : (((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1)))) *
      (((a + (b * (x) ^ 2)) + (c * (x) ^ 4)))⁻¹ = ((B * (2 * x ^ 1 * 1))) * ((A + (B * (x) ^ 2)))⁻¹
      + (((c * (2 * x ^ 1 * 1)) * (B)⁻¹)) * (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)))⁻¹ :=
      logDeriv_of_eq_const_mul_product (k := 1) u0n v00n v10n (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) (((-1) * 2 * x) * ((A * B))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (A + (B * (x) ^ 2)) = v0b at *
    generalize ((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root v1b 2 = yv1 at *
    try generalize I.root u0b 2 = yv2 at *
    try obtain rfl := sq0
    try obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.body rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc'
  simp only [rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "B")) (by grind)).const_add ((env "A"))).congr fun v =>
        by
      slope_values [rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c") * ((env "B"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "A"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads]) rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting]))

theorem rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.body F'
      [((.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))),
        (.pow (.int 2) (.int (-1)))), ((.app2 .add (.app2 .mul (.var "a")
        (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c")
        (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1))))), (.pow (.int 2) (.int (-1))))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions F' rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.result rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have dv00 : P.powDefined ((A + (B * (x) ^ 2))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P ((A + (B * (x) ^ 2))) ((2)⁻¹) (I.root ((A + (B * (x) ^ 2))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerEquals P (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹)
      (I.root (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) 2) := ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have g_A : A ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_B : B ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : (a + (c * (x) ^ 4)) = ((A + (B * (x) ^ 2))) * (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)))
      := by
    first
      | done
      | linear_combination (norm := (field_simp; ring1)) (((-1) * x ^ 2) * ((A * B))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((a + (c * (x) ^ 4))) 2 := by grind
  have u0n : (a + (c * (x) ^ 4)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P ((a + (c * (x) ^ 4))) ((2)⁻¹) (I.root ((a + (c * (x) ^ 4))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : ((c * (4 * x ^ 3 * 1))) * ((a + (c * (x) ^ 4)))⁻¹ = ((B * (2 * x ^ 1 * 1))) *
      ((A + (B * (x) ^ 2)))⁻¹ + (((c * (2 * x ^ 1 * 1)) * (B)⁻¹)) *
      (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)))⁻¹ := logDeriv_of_eq_const_mul_product (k := 1) u0n v00n v10n
      (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) (((-1) * 2 * x) * ((A * B))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (A + (B * (x) ^ 2)) = v0b at *
    generalize ((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root v1b 2 = yv1 at *
    try generalize I.root u0b 2 = yv2 at *
    try obtain rfl := sq0
    try obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.body rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc'
  simp only [rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "B")) (by grind)).const_add ((env "A"))).congr fun v =>
        by
      slope_values [rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c") * ((env "B"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "A"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads]) rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting]))

theorem rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.body F'
      [((.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))),
        (.pow (.int 2) (.int (-1)))), ((.app2 .add (.app2 .mul (.var "a")
        (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c")
        (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1))))), (.pow (.int 2) (.int (-1))))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions F' rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.result rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have dv00 : P.powDefined ((A + (B * (x) ^ 2))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P ((A + (B * (x) ^ 2))) ((2)⁻¹) (I.root ((A + (B * (x) ^ 2))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerEquals P (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹)
      (I.root (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) 2) := ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have g_A : A ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_B : B ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = ((A + (B * (x) ^ 2))) *
      (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) := by
    first
      | done
      | linear_combination (norm := (field_simp; ring1)) (((-1) * x ^ 2) * ((A * B))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) 2 := by grind
  have u0n : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) ((2)⁻¹)
      (I.root (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : (((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1)))) *
      (((a + (b * (x) ^ 2)) + (c * (x) ^ 4)))⁻¹ = ((B * (2 * x ^ 1 * 1))) * ((A + (B * (x) ^ 2)))⁻¹
      + (((c * (2 * x ^ 1 * 1)) * (B)⁻¹)) * (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)))⁻¹ :=
      logDeriv_of_eq_const_mul_product (k := 1) u0n v00n v10n (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) (((-1) * 2 * x) * ((A * B))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (A + (B * (x) ^ 2)) = v0b at *
    generalize ((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root v1b 2 = yv1 at *
    try generalize I.root u0b 2 = yv2 at *
    try obtain rfl := sq0
    try obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.body rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc'
  simp only [rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "B")) (by grind)).const_add ((env "A"))).congr fun v =>
        by
      slope_values [rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c") * ((env "B"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "A"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads]) rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting]))

theorem rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.body F'
      [((.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))),
        (.pow (.int 2) (.int (-1)))), ((.app2 .add (.app2 .mul (.var "a")
        (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c")
        (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1))))), (.pow (.int 2) (.int (-1))))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions F' rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.result rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have dv00 : P.powDefined ((A + (B * (x) ^ 2))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P ((A + (B * (x) ^ 2))) ((2)⁻¹) (I.root ((A + (B * (x) ^ 2))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerEquals P (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹)
      (I.root (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) 2) := ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have g_A : A ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_B : B ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : (a + (c * (x) ^ 4)) = ((A + (B * (x) ^ 2))) * (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)))
      := by
    first
      | done
      | linear_combination (norm := (field_simp; ring1)) (((-1) * x ^ 2) * ((A * B))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((a + (c * (x) ^ 4))) 2 := by grind
  have u0n : (a + (c * (x) ^ 4)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P ((a + (c * (x) ^ 4))) ((2)⁻¹) (I.root ((a + (c * (x) ^ 4))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : ((c * (4 * x ^ 3 * 1))) * ((a + (c * (x) ^ 4)))⁻¹ = ((B * (2 * x ^ 1 * 1))) *
      ((A + (B * (x) ^ 2)))⁻¹ + (((c * (2 * x ^ 1 * 1)) * (B)⁻¹)) *
      (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)))⁻¹ := logDeriv_of_eq_const_mul_product (k := 1) u0n v00n v10n
      (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) (((-1) * 2 * x) * ((A * B))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (A + (B * (x) ^ 2)) = v0b at *
    generalize ((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root v1b 2 = yv1 at *
    try generalize I.root u0b 2 = yv2 at *
    try obtain rfl := sq0
    try obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.body rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc'
  simp only [rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "B")) (by grind)).const_add ((env "A"))).congr fun v =>
        by
      slope_values [rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c") * ((env "B"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "A"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads]) rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting]))

end OSR.Rubi
