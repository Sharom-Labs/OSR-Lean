module

public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantExcluded
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios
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
theorem rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.heads]) rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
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
theorem rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads]) rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex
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
theorem rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads]) rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]))

theorem rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.var "n")))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.conditions F' rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p, env "q" = q at *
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
  have h1 : P.powDefined (a + (c * P.pow (x) ((2 * n)))) p := by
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
  have e0 : (a + (c * P.pow (x) ((2 * n)))) = (1) * (((d + (e * P.pow (x) (n)))) *
      (((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * P.pow (x) (n))) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := (c * ((2 * n) * P.pow x ((2 * n) + -1))))
      (v' := (e * (n * P.pow x (n + -1)))) (w' := ((c * (n * P.pow x (n + -1))) * (e)⁻¹)) u0 v0 w0
      e0 (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4 q5 q6
    grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * P.pow (x) (n)))) (q) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((f * x)) (m)) * (P.pow ((d + (e * P.pow (x) (n)))) (q)) *
      h5

theorem rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.heads]) rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting]))

theorem rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))),
        ((.app2 .add (.var "c") (.app2 .mul (.var "a") (.pow (.var "x")
        (.app2 .mul (.int 2) (.var "n"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.conditions F' rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "mn2" = mn2, env
      "n" = n, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  obtain rfl : ((-2) * n) = mn2 := q1.symm
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x (((2 * n) * p)) (P.pow x (((2 * n) * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (a1.zpow L (-2)).congr (b := ((-2) * n)) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (((a1.zpow L j1).zpow L (-2)).add L a2).congr
      (b := ((2 * n) * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a1.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := (a0.add L (a2.zpow L (-1))).congr (b := (m + ((((-1) * 2) * n) * p)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L (a1.zpow L (-2))).congr
      (b := (((-2) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerEquals.int L x0 (-1)).add L (a1.zpow L (2))).congr
      (b := ((2 * n) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined ((c + (a * P.pow (x) ((2 * n))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((c + (a * P.pow (x) ((2 * n))))) (p)
      (P.pow ((c + (a * P.pow (x) ((2 * n))))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d9, w9⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d10 := v00.1
  have e0 : (a + (c * P.pow (x) (((-2) * n)))) = P.pow x (((-2) * n)) *
      ((c + (a * P.pow (x) ((2 * n))))) := by
    try simp only [w3, w4, w5, w6, w7, w8]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x (((2 * n) * p)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((a + (c * P.pow (x) (((-2) * n))))) (p)
      (P.pow ((a + (c * P.pow (x) (((-2) * n))))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d11 := u00.1
  obtain ⟨d12, w12⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : ((c * (((-2) * n) * P.pow x (((-2) * n) + -1)))) *
      ((a + (c * P.pow (x) (((-2) * n)))))⁻¹ = ((((-1) * 2) * n)) * x⁻¹ +
      ((a * ((2 * n) * P.pow x ((2 * n) + -1)))) * ((c + (a * P.pow (x) ((2 * n)))))⁻¹ :=
      logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w3, w4, w5, w6, w7, w8]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x (((2 * n) * p)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (c * P.pow (x) (((-2) * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w12 ⊢
    generalize (c + (a * P.pow (x) ((2 * n)))) = v0b at *
    try simp only [w3, w4, w5, w6, w7, w8, w9, w12, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w3, w4, w5, w6, w7, w8, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x (((2 * n) * p)) = y2 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v ((2 * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := ((-2) * (env "n")))
          (by grind)).zpow L (-1)).congr (by push_cast; ring)).1
      all_goals try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (2 * (env "n"))) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting] at hv
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v ((2 * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := ((-2) * (env "n")))
          (by grind)).zpow L (-1)).congr (by push_cast; ring)).1
      grind)).const_mul (c := (env "a")) (by grind)).const_add ((env "c"))).congr fun v => by
      slope_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.heads]) rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting]))

theorem rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "mn" = mn, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2⟩ := hc
  subst hj1
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain rfl : ((-1) * n) = mn := q2.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  have d2 := a0.1
  obtain ⟨d3, w3⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a1.add L ((PowerEquals.int L x0 j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d5 := a1.1
  have e0 : (f * x) = (f) * x := by
    try simp only [w1, w3, w4]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (m) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((f * x)) (m) (P.pow ((f * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d6 := u00.1
  obtain ⟨d7, w7⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_f : f ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c71 := L.pow.int_defined (f) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (f * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w7 ⊢
    try simp only [w1, w3, w4, w7, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w1, w3, w4, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (m) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads]) rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]))

theorem rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "n") (.var "q"))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))
        (.pow (.var "e") (.int (-1))))), (.var "q"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "mn"
      = mn, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3, q4, q5⟩ := hc
  subst hj1
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain rfl : ((-1) * n) = mn := q2.symm
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  have d3 := a1.1
  obtain ⟨d4, w4⟩ := (a1.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a2.add L ((a1.zpow L j1).zpow L (-1))).congr
      (b := (n * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := (a0.add L (a2.zpow L (-1))).congr (b := (m + (((-1) * n) * q)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L (a1.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  have dv00 : P.powDefined ((1 + ((d * P.pow (x) (n)) * (e)⁻¹))) (q) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((d * P.pow (x) (n)) * (e)⁻¹))) (q)
      (P.pow ((1 + ((d * P.pow (x) (n)) * (e)⁻¹))) (q)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d9, w9⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d10 := v00.1
  have e0 : (d + (e * P.pow (x) (((-1) * n)))) = (e) * P.pow x (((-1) * n)) *
      ((1 + ((d * P.pow (x) (n)) * (e)⁻¹))) := by
    try simp only [w2, w4, w5, w6, w7, w8]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((n * q)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((d + (e * P.pow (x) (((-1) * n))))) (q)
      (P.pow ((d + (e * P.pow (x) (((-1) * n))))) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d11 := u00.1
  obtain ⟨d12, w12⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((e * (((-1) * n) * P.pow x (((-1) * n) + -1)))) *
      ((d + (e * P.pow (x) (((-1) * n)))))⁻¹ = (((-1) * n)) * x⁻¹ +
      (((d * (n * P.pow x (n + -1))) * (e)⁻¹)) * ((1 + ((d * P.pow (x) (n)) * (e)⁻¹)))⁻¹ :=
      logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w2, w4, w5, w6, w7, w8]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * q)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have c121 := L.pow.int_defined (e) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + q)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (d + (e * P.pow (x) (((-1) * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w12 ⊢
    generalize (1 + ((d * P.pow (x) (n)) * (e)⁻¹)) = v0b at *
    try simp only [w2, w4, w5, w6, w7, w8, w9, w12, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w4, w5, w6, w7, w8, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * q)) = y2 at *
    try generalize P.pow v0b (q) = yv0 at *
    try generalize P.pow u0b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hv
      grind)).const_mul (c := (env "d") * ((env "e"))⁻¹) (by grind)).const_add (1)).congr fun v =>
        by
      slope_values [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads]) rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]))

theorem rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "mn")),
        ((.var "x"), (.app2 .mul (.var "mn") (.var "q"))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d")
        (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "mn")))) (.pow (.var "e") (.int (-1))))),
        (.var "q"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.conditions F' rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "mn" = mn, env
      "n2" = n2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3, q4⟩ := hc
  subst hj1
  obtain rfl : ((-2) * mn) = n2 := q1.symm
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (mn) (P.pow x (mn)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((mn * q)) (P.pow x ((mn * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (a1.zpow L (-2)).congr (b := ((-2) * mn)) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := ((a1.zpow L j1).add L (a2.zpow L (-1))).congr
      (b := (((-1) * mn) * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a1.zpow L (-1)).congr (b := ((-1) * mn)) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := (a0.add L a2).congr (b := (m + (mn * q))) (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (mn + (-1)))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerEquals.int L x0 (-1)).add L (a1.zpow L (-1))).congr
      (b := (((-1) * mn) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹))) (q) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹))) (q)
      (P.pow ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹))) (q)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d9, w9⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d10 := v00.1
  have e0 : (d + (e * P.pow (x) (mn))) = (e) * P.pow x (mn) *
      ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹))) := by
    try simp only [w3, w4, w5, w6, w7, w8]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (mn) = y1 at *
    all_goals try generalize P.pow x ((mn * q)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((d + (e * P.pow (x) (mn)))) (q) (P.pow ((d + (e * P.pow (x) (mn)))) (q))
      := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d11 := u00.1
  obtain ⟨d12, w12⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((e * (mn * P.pow x (mn + -1)))) * ((d + (e * P.pow (x) (mn))))⁻¹ = (mn) * x⁻¹ +
      (((d * (((-1) * mn) * P.pow x (((-1) * mn) + -1))) * (e)⁻¹)) *
      ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w3, w4, w5, w6, w7, w8]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (mn) = y1 at *
    try generalize P.pow x ((mn * q)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have c121 := L.pow.int_defined (e) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + q)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (d + (e * P.pow (x) (mn))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w12 ⊢
    generalize (1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹)) = v0b at *
    try simp only [w3, w4, w5, w6, w7, w8, w9, w12, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w3, w4, w5, w6, w7, w8, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (mn) = y1 at *
    try generalize P.pow x ((mn * q)) = y2 at *
    try generalize P.pow v0b (q) = yv0 at *
    try generalize P.pow u0b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v (((-1) * (env "mn"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "mn")) (by grind)).zpow
          L (-1)).congr (by push_cast; ring)).1
      all_goals try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := ((-1) * (env "mn"))) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting] at hv
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v (((-1) * (env "mn"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "mn")) (by grind)).zpow
          L (-1)).congr (by push_cast; ring)).1
      grind)).const_mul (c := (env "d") * ((env "e"))⁻¹) (by grind)).const_add (1)).congr fun v =>
        by
      slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.heads]) rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting]))

theorem rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "n") (.var "p"))),
        ((.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.conditions F' rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "mn"
      = mn, env "n" = n, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  obtain rfl : ((-1) * n) = mn := q1.symm
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((n * p)) (P.pow x ((n * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (a2.add L ((a1.zpow L j1).zpow L (-1))).congr
      (b := (n * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a1.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a0.add L (a2.zpow L (-1))).congr (b := (m + (((-1) * n) * p)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L (a1.zpow L (2))).congr
      (b := ((2 * n) + (-1))) (by push_cast; ring)
  obtain ⟨d8, w8⟩ := (a1.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  obtain ⟨d9, w9⟩ := ((PowerEquals.int L x0 (-1)).add L (a1.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  have o0 : ((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (n))) =
      ((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))) := by
    simp only [w3, w4, w5, w6, w7, w8, w9]
    all_goals first | (field_simp; done) | (field_simp; ring1) | grind
  simp only [o0] at hF ⊢
  have dv00 : P.powDefined (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p)
      (P.pow (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d10, w10⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d11 := v00.1
  have e0 : ((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))) = P.pow x (((-1) * n)) *
      (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) := by
    try simp only [w3, w4, w5, w6, w7, w8, w9]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((n * p)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P (((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n)))) (p)
      (P.pow (((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n)))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d12 := u00.1
  obtain ⟨d13, w13⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : (((b * ((-1) * (P.pow (x) (n)) ^ (-2 : ℤ) * (n * P.pow x (n + -1)))) +
      (c * (n * P.pow x (n + -1))))) * (((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))))⁻¹ =
      (((-1) * n)) * x⁻¹ + (((a * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) * (((b + (a * P.pow (x) (n))) +
      (c * P.pow (x) ((2 * n)))))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w3, w4, w5, w6, w7, w8, w9]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * p)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w13 ⊢
    generalize ((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) = v0b at *
    try simp only [w3, w4, w5, w6, w7, w8, w9, w10, w13, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w3, w4, w5, w6, w7, w8, w9, one_zpow, zpow_neg_one, inv_zpow, zpow_neg,
      zpow_ofNat, pow_zpow_comm, inv_pow]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * p)) = y2 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.body rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting] at hc'
  simp only [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting] at hv ⊢
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v ((2 * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "n")) (by grind)).zpow
          L (2)).congr (by push_cast; ring)).1
      all_goals try grind,
      (hasNonzeroDerivativeNear_power_trinomial (E := E) (n := (env "n")) ((env "b")) (b := (env "a"))
        (c := (env "c")) (by simp_all) (by simp_all)
      (hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting] at hv
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v ((2 * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "n")) (by grind)).zpow
          L (2)).congr (by push_cast; ring)).1
      grind)).congr fun v => by
      slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.heads rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.heads]) rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting]))

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.body F'
      [((.var "x"), (.var "m")), ((.app2 .add (.pow (.var "d") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.conditions F' rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  obtain rfl := q1
  obtain ⟨hz, hE⟩ := hz
  have hU : P.powDefined (d + e * P.pow x n) q := by grind
  have hg : P.powDefined (f * x) m := by grind
  have E0 := L.pow.ne_zero _ _ hE
  have u0 := L.pow.ne_zero _ _ hU
  have dx : P.powDefined x n := by grind
  have hX := L.pow_two_mul dx
  have dxx := (L.alg.mul_int x n 2 dx).1
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at dxx
  have ew : d * (d ^ 2 + -1 * e ^ 2 * P.pow x (2 * n))⁻¹ + -1 * e * P.pow x n *
      (d ^ 2 + -1 * e ^ 2 * P.pow x (2 * n))⁻¹ = (d + e * P.pow x n)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have k := mul_inv_cancel₀ E0
    rw [hX] at k ⊢
    linear_combination k
  obtain ⟨h1, h2⟩ := J.inv _ _ hU
  have n1 := L.pow_ne hz
  have x0 := L.pow.ne_zero _ _ hz
  have g0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hg)
  rw [ew, show -1 * q = -q by ring, h2]
  refine ⟨by grind, by grind, by field_simp; ring, ?_⟩
  field_simp

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SimpleZeros I P rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.excluded := by
  intro env hc t hF e he
  slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hc
  simp only [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting, List.mem_singleton] at he
  obtain rfl := he
  have h1 : ∀ᶠ v in nhds t, P.powDefined v (env "n") := hF.mono fun v hv => by
    slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hv
    grind
  obtain ⟨f', h2, h3⟩ := exists_hasDerivAt_add_mul_pow_ne_zero_at_zero L (a := env "d" ^ 2) (b := -1 * env "e" ^ 2)
    (n := 2 * env "n") (by grind) (by grind) (by grind) (L.powDefined_two_mul h1.self_of_nhds)
  refine ⟨_, f', h1.mono fun v hv => ⟨?_, ?_⟩, h2, h3⟩
  · have h4 := L.powDefined_two_mul hv
    slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting]
    grind
  · slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting]

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ => ⟨(rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros
      (InterpretationLaws.realWithHeads E)).excluded_point_isolated (InterpretationLaws.realWithHeads E),
    rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app2 .add (.pow (.var "d") (.int 2))
      (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
      (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))] _ fun env hc x hF hp => ?_)⟩⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hc hx ⊢
  have x0 : (∃ j : ℤ, env "m" = j) ∨ 0 < env "f" ∨ ¬∃ j : ℤ, env "n" = j := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact q2.imp id fun h => h.imp (fun h => by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at h
      exact h) id
  have hp := hp _ (List.mem_singleton.2 rfl)
  slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hp
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have hg : (PowerExtension.realWithHeads E).powDefined (f * x) m := by grind
  refine ⟨?_, .inr ⟨hp, 0, by simp⟩⟩
  rcases x0 with h | h | h
  · exact powDefined_of_mul_of_int_or_pos_real hg (.inl h) rfl
  · exact powDefined_of_mul_of_int_or_pos_real hg (.inr h) rfl
  · have dx : (PowerExtension.realWithHeads E).powDefined x n := by grind
    exact .inl (dx.resolve_right fun k => h k.2)

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_cuts_and_zeros ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.heads]) rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex 
    (fun E => rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting]))

theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.body F'
      [((.var "x"), (.var "m")), ((.app2 .add (.pow (.var "d") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.conditions F' rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  obtain rfl := q1
  obtain ⟨hz, hE⟩ := hz
  have hU : P.powDefined (d + e * P.pow x n) q := by grind
  have hg : P.powDefined (f * x) m := by grind
  have E0 := L.pow.ne_zero _ _ hE
  have u0 := L.pow.ne_zero _ _ hU
  have dx : P.powDefined x n := by grind
  have hX := L.pow_two_mul dx
  have dxx := (L.alg.mul_int x n 2 dx).1
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at dxx
  have ew : d * (d ^ 2 + -1 * e ^ 2 * P.pow x (2 * n))⁻¹ + -1 * e * P.pow x n *
      (d ^ 2 + -1 * e ^ 2 * P.pow x (2 * n))⁻¹ = (d + e * P.pow x n)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have k := mul_inv_cancel₀ E0
    rw [hX] at k ⊢
    linear_combination k
  obtain ⟨h1, h2⟩ := J.inv _ _ hU
  have n1 := L.pow_ne hz
  have x0 := L.pow.ne_zero _ _ hz
  have g0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hg)
  rw [ew, show -1 * q = -q by ring, h2]
  refine ⟨by grind, by grind, by field_simp; ring, ?_⟩
  field_simp

theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    :
    SimpleZeros I P rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.excluded := by
  intro env hc t hF e he
  slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hc
  simp only [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting, List.mem_singleton] at he
  obtain rfl := he
  have h1 : ∀ᶠ v in nhds t, P.powDefined v (env "n") := hF.mono fun v hv => by
    slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hv
    grind
  obtain ⟨f', h2, h3⟩ := exists_hasDerivAt_add_mul_pow_ne_zero_at_zero L (a := env "d" ^ 2) (b := -1 * env "e" ^ 2)
    (n := 2 * env "n") (by grind) (by grind) (by grind) (L.powDefined_two_mul h1.self_of_nhds)
  refine ⟨_, f', h1.mono fun v hv => ⟨?_, ?_⟩, h2, h3⟩
  · have h4 := L.powDefined_two_mul hv
    slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting]
    grind
  · slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting]

theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
      ⟨(rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros (InterpretationLaws.realWithHeads E)).excluded_point_isolated (InterpretationLaws.realWithHeads E),
    rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app2 .add (.pow (.var "d") (.int 2))
      (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
      (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))] _ fun env hc x hF hp => ?_)⟩⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hc hx ⊢
  have x0 : (∃ j : ℤ, env "m" = j) ∨ 0 < env "f" ∨ ¬∃ j : ℤ, env "n" = j := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact q2.imp id fun h => h.imp (fun h => by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at h
      exact h) id
  have hp := hp _ (List.mem_singleton.2 rfl)
  slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hp
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have hg : (PowerExtension.realWithHeads E).powDefined (f * x) m := by grind
  refine ⟨?_, .inr ⟨hp, 0, by simp⟩⟩
  rcases x0 with h | h | h
  · exact powDefined_of_mul_of_int_or_pos_real hg (.inl h) rfl
  · exact powDefined_of_mul_of_int_or_pos_real hg (.inr h) rfl
  · have dx : (PowerExtension.realWithHeads E).powDefined x n := by grind
    exact .inl (dx.resolve_right fun k => h k.2)

theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_cuts_and_zeros ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.heads]) rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex 
    (fun E => rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting]))

end OSR.Rubi
