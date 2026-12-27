module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 1.4.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.conditions rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.body F'
      [((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.conditions F' rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.result
      rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "i" = i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have hz0 := hz
  have k0 : (i * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : i ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((g + (h * x)) + (i * (x) ^ 2)) = (i * (c)⁻¹) * (((a + (b * x)) + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((g + (h * x)) + (i * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have k1 : ((i * (c)⁻¹)) = (i * (c)⁻¹) := by first | rfl | grind | field_simp
  rw [← k1] at k0 e0
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((m + (((-1) * 1) * (2)⁻¹))) = j := by
    have : (∃ j : ℤ, ((m + (((-1) * 1) * (2)⁻¹))) = j) := by first | assumption | simp_all
    exact this
  obtain ⟨ru, rv, ru0, rv0, d1, h5⟩ := L.pow_eq_root_ratio_mul_pow (m := m) hj (by ring) (by grind) (hz0) k0 e0
  have l := logarithmic_derivative_eq_of_proportional (u' := ((h * 1) + (i * (2 * x ^ 1 * 1))))
      (v' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination 2⁻¹ * l
  · first
      | linear_combination (P.pow (((d + (e * x)) + (f * I.root (((a + (b * x)) + (c * (x) ^ 2)))
            2))) (n)) * h5
      | linear_combination (norm := (ring_nf; done)) (P.pow
            (((d + (e * x)) + (f * I.root (((a + (b * x)) + (c * (x) ^ 2))) 2))) (n)) * h5
      | (simp only [mul_inv]; linear_combination (P.pow (((d + (e * x)) +
            (f * I.root (((a + (b * x)) + (c * (x) ^ 2))) 2))) (n)) * h5)

theorem rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.heads
    rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.heads], fun E _ => rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_of_laws
      (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "m" : ℝ) = j) ∨ 0 < env "i" * (env "c")⁻¹ := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q5
      slope_values [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "i" = i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have e0 : ((g + (h * x)) + (i * (x) ^ 2)) = (i * (c)⁻¹) * (((a + (b * x)) + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x"
    rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.conditions rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.body rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.offCutComplex :=
      by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc'
  simp only [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hv ⊢
      try grind,
      (hasNonzeroDerivativeNear_trinomial ((env "a")) (b := (env "b")) (c := (env "c")) (by
      slope_values [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc
      grind) t).congr fun v => by
      slope_values [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.heads
    rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.heads])
      rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting]))

theorem rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.conditions rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.conditions F' rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.result
      rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "i" =
      i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : (i * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : i ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (g + (i * (x) ^ 2)) = (i * (c)⁻¹) * ((a + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (g + (i * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have k1 : ((i * (c)⁻¹)) = (i * (c)⁻¹) := by first | rfl | grind | field_simp
  rw [← k1] at k0 e0
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((m + (((-1) * 1) * (2)⁻¹))) = j := by
    have : (∃ j : ℤ, ((m + (((-1) * 1) * (2)⁻¹))) = j) := by first | assumption | simp_all
    exact this
  obtain ⟨ru, rv, ru0, rv0, d1, h5⟩ := L.pow_eq_root_ratio_mul_pow (m := m) hj (by ring) (by grind) (hz0) k0 e0
  have l := logarithmic_derivative_eq_of_proportional (u' := (i * (2 * x ^ 1 * 1))) (v' := (c * (2 * x ^ 1 * 1))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination 2⁻¹ * l
  · first
      | linear_combination (P.pow (((d + (e * x)) + (f * I.root ((a + (c * (x) ^ 2))) 2))) (n)) * h5
      | linear_combination (norm := (ring_nf; done)) (P.pow
            (((d + (e * x)) + (f * I.root ((a + (c * (x) ^ 2))) 2))) (n)) * h5
      | (simp only [mul_inv]; linear_combination (P.pow (((d + (e * x)) +
            (f * I.root ((a + (c * (x) ^ 2))) 2))) (n)) * h5)

theorem rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.heads
    rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.heads], fun E _ => rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_holds_of_laws
      (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "m" : ℝ) = j) ∨ 0 < env "i" * (env "c")⁻¹ := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q4
      slope_values [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "i" =
      i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e0 : (g + (i * (x) ^ 2)) = (i * (c)⁻¹) * ((a + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x"
    rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.conditions rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.body rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.offCutComplex :=
      by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc'
  simp only [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c")) (by
      slope_values [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc
      grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.heads
    rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.heads])
      rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting]))

theorem rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.conditions rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.body F'
      [((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.conditions F' rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.result
      rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "i" = i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have hz0 := hz
  have k0 : (i * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : i ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((g + (h * x)) + (i * (x) ^ 2)) = (i * (c)⁻¹) * (((a + (b * x)) + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((g + (h * x)) + (i * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have k1 : ((i * (c)⁻¹)) = (i * (c)⁻¹) := by first | rfl | grind | field_simp
  rw [← k1] at k0 e0
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((m + (1 * (2)⁻¹))) = j := by
    have : (∃ j : ℤ, ((m + (1 * (2)⁻¹))) = j) := by first | assumption | simp_all
    exact this
  obtain ⟨ru, rv, ru0, rv0, d1, h5⟩ := L.pow_eq_inverse_root_ratio_mul_pow (m := m) hj (by ring) (by grind) (hz0) k0 e0
  have l := logarithmic_derivative_eq_of_proportional (u' := ((h * 1) + (i * (2 * x ^ 1 * 1))))
      (v' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (P.pow (((d + (e * x)) + (f * I.root (((a + (b * x)) + (c * (x) ^ 2))) 2)))
      (n)) * h5

theorem rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.heads
    rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.heads], fun E _ => rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_of_laws
      (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "m" : ℝ) = j) ∨ 0 < env "i" * (env "c")⁻¹ := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q5
      slope_values [rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "i" = i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have e0 : ((g + (h * x)) + (i * (x) ^ 2)) = (i * (c)⁻¹) * (((a + (b * x)) + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x"
    rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.conditions rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.body rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.offCutComplex :=
      by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc'
  simp only [rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hv ⊢
      try grind,
      (hasNonzeroDerivativeNear_trinomial ((env "a")) (b := (env "b")) (c := (env "c")) (by
      slope_values [rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc
      grind) t).congr fun v => by
      slope_values [rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.heads
    rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.heads])
      rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting]))

theorem rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.conditions rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.conditions F' rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.result
      rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "i" =
      i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : (i * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : i ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (g + (i * (x) ^ 2)) = (i * (c)⁻¹) * ((a + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (g + (i * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have k1 : ((i * (c)⁻¹)) = (i * (c)⁻¹) := by first | rfl | grind | field_simp
  rw [← k1] at k0 e0
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((m + (1 * (2)⁻¹))) = j := by
    have : (∃ j : ℤ, ((m + (1 * (2)⁻¹))) = j) := by first | assumption | simp_all
    exact this
  obtain ⟨ru, rv, ru0, rv0, d1, h5⟩ := L.pow_eq_inverse_root_ratio_mul_pow (m := m) hj (by ring) (by grind) (hz0) k0 e0
  have l := logarithmic_derivative_eq_of_proportional (u' := (i * (2 * x ^ 1 * 1))) (v' := (c * (2 * x ^ 1 * 1))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (P.pow (((d + (e * x)) + (f * I.root ((a + (c * (x) ^ 2))) 2))) (n)) * h5

theorem rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.heads
    rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.heads], fun E _ => rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_holds_of_laws
      (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "m" : ℝ) = j) ∨ 0 < env "i" * (env "c")⁻¹ := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q4
      slope_values [rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "i" =
      i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e0 : (g + (i * (x) ^ 2)) = (i * (c)⁻¹) * ((a + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x"
    rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.conditions rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.body rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.offCutComplex :=
      by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc'
  simp only [rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c")) (by
      slope_values [rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc
      grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.heads
    rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.heads])
      rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting]))

theorem rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting.body F'
      [((.var "x"), (.var "m")), ((.app2 .add (.var "c")
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n")))),
        (.app2 .mul (.int (-1)) (.var "q")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting.conditions F' rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting.result rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "nn" = nn, env "p" = p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain ⟨hz, hV⟩ := hz
  have hU : P.powDefined (c + d * P.pow x n) q := by grind
  have he : P.powDefined (e * x) m := by grind
  have dx : P.powDefined x n := by grind
  have hX := L.pow_two_mul dx
  have dxx := (L.alg.mul_int x n 2 dx).1
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at dxx
  have ee : c ^ 2 + -1 * d ^ 2 * P.pow x (2 * n) =
      (c + d * P.pow x n) * (c - d * P.pow x n) := by
    rw [hX]
    ring
  have ew : c + -1 * d * P.pow x n = c - d * P.pow x n := by ring
  have hD := L.pow_neg_defined hU
  rw [ew, show -1 * q = -q by ring] at hV
  obtain ⟨m1, m2⟩ : P.powDefined ((c + d * P.pow x n) * (c - d * P.pow x n)) (-q) ∧
      P.pow ((c + d * P.pow x n) * (c - d * P.pow x n)) (-q) =
        P.pow (c + d * P.pow x n) (-q) * P.pow (c - d * P.pow x n) (-q) := by
    rcases q1 with ⟨j, rfl⟩ | h
    · have h0 := mul_ne_zero (L.pow.ne_zero _ _ hU) (L.pow.ne_zero _ _ hV)
      have e1 : -(j : 𝕜) = ((-j : ℤ) : 𝕜) := by push_cast; rfl
      rw [e1, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, mul_zpow]
      exact ⟨L.pow.int_defined _ _ h0, rfl⟩
    · exact J.conj c (d * P.pow x n) (-q) h hD hV
  have n1 := L.pow_ne hV
  have n2 := L.pow_ne hU
  have n3 := L.pow_ne hz
  have n4 := L.pow_ne m1
  have x0 := L.pow.ne_zero _ _ hz
  rw [ee, ew, show -1 * q = -q by ring]
  refine ⟨by grind, by grind, by ring, ?_⟩
  rw [m2, L.pow_neg hU]
  field_simp

theorem rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting.body rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := ((-1) * (env "d"))) (by grind)).const_add ((env "c"))).congr fun v =>
        by
      slope_values [rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting.heads rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting.heads]) rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting]))

end OSR.Rubi
