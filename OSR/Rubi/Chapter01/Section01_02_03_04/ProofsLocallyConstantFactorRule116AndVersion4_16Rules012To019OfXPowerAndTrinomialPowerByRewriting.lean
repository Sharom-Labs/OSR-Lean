module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.3.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "d1") (.var "d2"))
        (.app2 .mul (.app2 .mul (.var "e1") (.var "e2")) (.pow (.var "x") (.var "n")))),
        (.var "q"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1, env
      "e2" = e2, env "f" = f, env "n" = n, env "n2" = n2, env "non2" = non2, env "p" = p, env "q" =
      q at *
  generalize I.ext.fn "k" [q] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain rfl : (n * (2)⁻¹) = non2 := q2.symm
  have hx : P.powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : P.powDefined (d1 + (e1 * P.pow (x) ((n * (2)⁻¹)))) q := by grind
  have h2 : P.powDefined (d2 + (e2 * P.pow (x) ((n * (2)⁻¹)))) q := by grind
  have e0 : ((d1 * d2) + ((e1 * e2) * P.pow (x) (n))) =
      (d1 + (e1 * P.pow (x) ((n * (2)⁻¹)))) * (d2 + (e2 * P.pow (x) ((n * (2)⁻¹)))) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (q + -1 * K) (u' := (e1 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
      (v' := (e2 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
    (z' := ((e1 * e2) * (n * P.pow x (n + -1)))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1, env
      "e2" = e2, env "f" = f, env "n" = n, env "n2" = n2, env "non2" = non2, env "p" = p, env "q" =
      q at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain rfl : (n * (2)⁻¹) = non2 := q2.symm
  have hx : (PowerExtension.realWithHeads E).powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : (PowerExtension.realWithHeads E).powDefined (d1 + (e1 * (PowerExtension.realWithHeads E).pow (x)
      ((n * (2)⁻¹)))) q := by grind
  have h2 : (PowerExtension.realWithHeads E).powDefined (d2 + (e2 * (PowerExtension.realWithHeads E).pow (x)
      ((n * (2)⁻¹)))) q := by grind
  have e0 : ((d1 * d2) + ((e1 * e2) * (PowerExtension.realWithHeads E).pow (x) (n))) =
      (d1 + (e1 * (PowerExtension.realWithHeads E).pow (x) ((n * (2)⁻¹)))) *
        (d2 + (e2 * (PowerExtension.realWithHeads E).pow (x) ((n * (2)⁻¹)))) := by grind
  exact powDefined_of_eq_product_real h1 h2 e0

theorem rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting] at hv ⊢
      have h1 : (PowerExtension.complexWithHeads E).powDefined v (env "n" * 2⁻¹) := by grind
      have h2 := (InterpretationLaws.complexWithHeads E).powDefined_two_mul h1
      rwa [show 2 * (env "n" * 2⁻¹) = env "n" by ring] at h2)

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.heads]) rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting]))

theorem rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) p := by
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
  have e0 : (c) * ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) =
      (((b * (2)⁻¹) + (c * P.pow (x) (n)))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) (w' := (c * (n * P.pow x (n + -1)))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((f * x)) (m)) * (P.pow ((d + (e * P.pow (x) (n)))) (q)) * h5

theorem rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hv
      grind)).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr fun v =>
        by
      slope_values [rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads]) rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]))

theorem rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.var "n")))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5, q6⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain ⟨hz0, hz1⟩ := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * P.pow (x) (n))) =
      ((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) p := by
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
  have e0 : ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) = (1) *
      (((d + (e * P.pow (x) (n)))) * (((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * P.pow (x) (n))) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := ((b * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) (v' := (e * (n * P.pow x (n + -1))))
      (w' := ((c * (n * P.pow x (n + -1))) * (e)⁻¹)) u0 v0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4 q5 q6
    grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * P.pow (x) (n)))) (q) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((f * x)) (m)) * (P.pow ((d + (e * P.pow (x) (n)))) (q)) *
      h5

theorem rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hv
      grind)).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hv
      grind)).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads]) rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]))

end OSR.Rubi
