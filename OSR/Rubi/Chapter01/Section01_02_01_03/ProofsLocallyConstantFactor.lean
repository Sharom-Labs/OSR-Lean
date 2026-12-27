module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.1.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul
        (.app2 .mul (.var "e") (.var "g")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨⟨_, j, hj⟩, hm, q, hc⟩ := hc
  subst hm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have e0 : d * f + e * g * x ^ 2 = (d + e * x) * (f + g * x) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * K) u0 v0 e0 (show e * g * (2 * x ^ 1) = e * (f + g * x) +
      (d + e * x) * g by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting.heads rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, hm, q, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, -⟩ := hx
  subst hm
  exact powDefined_of_eq_product_real h1 h2 (by linear_combination (-x) * q)

theorem rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by slope_values [rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting.heads rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting.heads]) rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_03Rule011TwoLinearPowersTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
        (.app2 .mul (.var "c") (.var "e")) (.pow (.var "x") (.int 3)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨q, q2, hm, ⟨_, j, hj⟩, hc⟩ := hc
  subst hm
  obtain ⟨⟨h1, h3⟩, h2⟩ := hF
  have e0 : a * d + c * e * x ^ 3 = (d + e * x) * (a + b * x + c * x ^ 2) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * K) u0 v0 e0 (show c * e * (3 * x ^ 2) = e *
      (a + b * x + c * x ^ 2) + (d + e * x) * (b + c * (2 * x ^ 1)) by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting.heads rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "p" = p at *
  obtain ⟨q, q2, hm, -⟩ := hc
  obtain ⟨⟨h1, -⟩, h2⟩ := hx
  subst hm
  exact powDefined_of_eq_product_real h1 h2 (by linear_combination (-x) * q - x ^ 2 * q2)

theorem rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by slope_values [rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting.heads rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting.heads]) rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.var "x"))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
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
  have e0 : (c) * ((a + (b * x)) + (c * (x) ^ 2)) = (((b * (2)⁻¹) + (c * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := (c * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d + (e * x))) (m)) * (P.pow ((f + (g * x))) (n)) * h5

theorem rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting.heads rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting.heads]) rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_03Rule007TwoLinearPowersTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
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
  · rw [g0']; linear_combination (P.pow ((d + (e * x))) (m)) * (P.pow ((f + (g * x))) (n)) * h5

theorem rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting.heads rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting.heads]) rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_03Rule091TwoLinearPowersTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (e * (g)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : g ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : e ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (d + (e * x)) = (e * (g)⁻¹) * ((f + (g * x))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d + (e * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (d + (e * x)) m := by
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
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((d + (e * x))) (m) * (P.pow ((f + (g * x))) (m))⁻¹ * P.pow ((f + (g * x))) (m) =
      P.pow ((d + (e * x))) (m) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := (e * 1)) (v' := (g * 1)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  obtain ⟨g0, g0'⟩ := L.alg.add ((f + (g * x))) (m) (n) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination m * l
  · rw [g0']; linear_combination (P.pow ((f + (g * x))) (n)) *
      (P.pow (((a + (b * x)) + (c * (x) ^ 2))) (p)) * h5

theorem rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.heads rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "m" : ℝ) = j) ∨ 0 < env "e" * (env "g")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact q2.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (d + (e * x)) = (e * (g)⁻¹) * ((f + (g * x))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "g")) (by
      slope_values [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting] at hc
      grind)).const_add ((env "f"))).congr fun v => by
      slope_values [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.heads rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.heads]) rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.conditions rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.conditions F' rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.result rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : (e : 𝕜) ≠ 0 := by simp_all
  have e0 : (e * x) = (e) * (x) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (e * x) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((e * x)) 2 := by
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
  have h5 : I.root (x) 2 * (I.root ((e * x)) 2)⁻¹ * (I.root (x) 2)⁻¹ = (I.root ((e * x)) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (e * 1)) (v' := 1) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination ((f + (g * x))) * (I.root (((a + (b * x)) + (c * (x) ^ 2))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) ((f + (g * x))) *
            (I.root (((a + (b * x)) + (c * (x) ^ 2))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination ((f + (g * x))) *
            (I.root (((a + (b * x)) + (c * (x) ^ 2))) 2)⁻¹ * h5)

theorem rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.heads rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.heads], fun E _ => rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "e" := by
    obtain ⟨q1, q2⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨q1, q2⟩ := hc
  have e0 : (e * x) = (e) * (x) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (e * x) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.conditions rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.body rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting] at hc'
  simp only [rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting] at hv ⊢,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.heads rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.heads]) rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_03Rule061LinearOverProductOfSqrtXAndSqrtQuadraticRewriting]))

theorem rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "p")),
        ((.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" =
      n, env "p" = p at *
  have q1 := hc
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (p) (P.pow x (p)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.add L a1).congr (b := (m + p)) (by push_cast; ring)
  have dv00 : P.powDefined ((b + (c * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * x))) (p) (P.pow ((b + (c * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (e * x) = (e) * x := by
    try simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((e * x)) (m) (P.pow ((e * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    try simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P (((b * x) + (c * (x) ^ 2))) (p) (P.pow (((b * x) + (c * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d4 := u10.1
  have l1 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := logarithmic_derivative_xPower_mul u1n v00n x0 (by
    try simp only [w1]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (p) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (b + (c * x)) = v0b at *
    try simp only [w1, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (p) = y1 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (m) = yv1 at *
    try generalize P.pow u1b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting.heads]) rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting]))

end OSR.Rubi
