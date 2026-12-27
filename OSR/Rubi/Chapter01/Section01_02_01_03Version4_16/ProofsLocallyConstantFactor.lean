module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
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

theorem rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
        (.app2 .mul (.var "c") (.var "e")) (.pow (.var "x") (.int 3)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting.result rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨hm, q, q2, ⟨_, j, hj⟩, hc⟩ := hc
  subst hm
  obtain ⟨h1, h2⟩ := hF
  have e0 : a * d + c * e * x ^ 3 = (d + e * x) * (a + b * x + c * x ^ 2) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * K) u0 v0 e0 (show c * e * (3 * x ^ 2) = e *
      (a + b * x + c * x ^ 2) + (d + e * x) * (b + c * (2 * x ^ 1)) by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting.heads rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "p" = p at *
  obtain ⟨hm, q, q2, -⟩ := hc
  obtain ⟨h1, h2⟩ := hx
  subst hm
  exact powDefined_of_eq_product_real h1 h2 (by linear_combination (-x) * q - x ^ 2 * q2)

theorem rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting.body rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by slope_values [rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting.heads rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting.heads]) rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.var "x"))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting.result rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (c) * ((a + (b * x)) + (c * (x) ^ 2)) = (((b * (2)⁻¹) + (c * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := (c * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d + (e * x))) (m)) * ((f + (g * x))) * h5

theorem rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting.body rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting.heads rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting.heads]) rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_03Version4_16Rule008LinearPowerTimesLinearTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.conditions rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.conditions F' rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.result rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : (e : 𝕜) ≠ 0 := by simp_all
  have e0 : (e * x) = (e) * (x) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (e * x) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((e * x)) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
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

theorem rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.heads rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.heads], fun E _ => rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "e" := by
    obtain ⟨q1, q2⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨q1, q2⟩ := hc
  have e0 : (e * x) = (e) * (x) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (e * x) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.conditions rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.body rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting] at hc'
  simp only [rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.heads rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.heads]) rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting]))

end OSR.Rubi
