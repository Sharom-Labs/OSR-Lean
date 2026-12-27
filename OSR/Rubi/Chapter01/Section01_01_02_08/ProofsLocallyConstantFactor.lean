module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.NoCommonDomain
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 1.1.2.8: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting.conditions rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting.conditions F' rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting.result rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "e" = e, env "f" = f, env "g" = g at *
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
      | linear_combination ((f + (g * x))) * (I.root ((a + (c * (x) ^ 2))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) ((f + (g * x))) *
            (I.root ((a + (c * (x) ^ 2))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination ((f + (g * x))) *
            (I.root ((a + (c * (x) ^ 2))) 2)⁻¹ * h5)

theorem rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting.heads rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting.heads], fun E _ => rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "e" := by
    obtain ⟨q1, q2⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨q1, q2⟩ := hc
  have e0 : (e * x) = (e) * (x) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (e * x) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting.conditions rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting.body rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting] at hc'
  simp only [rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting.heads rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting.heads]) rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting]))

theorem rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting.conditions rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting.body F'
      [((.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul
        (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))),
        (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1)))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting.conditions F' rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting.result rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (x) ^ 2)) = ((-1)) * ((((-1) * a) + (((-1) * b) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (b * (x) ^ 2)) (3 * (4)⁻¹) := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind |
      (have nq := not_integer (x := ((3 * (4)⁻¹) : 𝕜)) 3 4 (by decide) (by norm_num); have pd :=
        @InterpretationLaws.powDefined_of_int_or_powDefined 𝕜 _ I P; grind)
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((((-1) * a) + (((-1) * b) * (x) ^ 2))) ((3 * (4)⁻¹)) *
      (P.pow ((a + (b * (x) ^ 2))) ((3 * (4)⁻¹)))⁻¹ * (P.pow ((((-1) * a) + (((-1) * b) * (x) ^ 2)))
      ((3 * (4)⁻¹)))⁻¹ = (P.pow ((a + (b * (x) ^ 2))) ((3 * (4)⁻¹)))⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ b0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * (2 * x ^ 1 * 1))) (v' := (((-1) * b) * (2 * x ^ 1 * 1))) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-(3 * (4)⁻¹)) * l
  · first
      | linear_combination (x) * ((c + (d * x)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (x) * ((c + (d * x)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (x) * ((c + (d * x)))⁻¹ * h5)

theorem rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting.conditions rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting.body rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting] at hc'
  simp only [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((-1) * (env "b"))) (by
      slope_values [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting] at hc
      grind)).const_add (((-1) * (env "a")))).congr fun v => by
      slope_values [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting.heads rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting.heads]) rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting]))

theorem rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.conditions rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.conditions F' rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.result rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (x) ^ 2)) = (a) * ((1 + ((b * (x) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * (x) ^ 2))) 2 := by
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
  have h5 : I.root ((1 + ((b * (x) ^ 2) * (a)⁻¹))) 2 * (I.root ((a + (b * (x) ^ 2))) 2)⁻¹ *
      (I.root ((1 + ((b * (x) ^ 2) * (a)⁻¹))) 2)⁻¹ = (I.root ((a + (b * (x) ^ 2))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * (2 * x ^ 1 * 1))) (v' := ((b * (2 * x ^ 1 * 1)) * (a)⁻¹)) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((e * x)) 2)⁻¹ * ((c + (d * x)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * (I.root ((e * x)) 2)⁻¹ *
            ((c + (d * x)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((e * x)) 2)⁻¹ * ((c + (d * x)))⁻¹ *
            h5)

theorem rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.heads rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.heads], fun E _ => rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (a + (b * (x) ^ 2)) = (a) * ((1 + ((b * (x) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (b * (x) ^ 2)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.conditions rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.body rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting] at hc'
  simp only [rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "b") * ((env "a"))⁻¹) (by
      slope_values [rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.heads rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.heads]) rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting]))

theorem rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.var "p")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.var "p")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))),
        (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "p" = p at *
  generalize I.ext.fn "k" [n] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3, q4, q5, q6⟩ := hc
  subst hj1
  have sc0 : (a + (b * (x) ^ 2)) = a * (((1 + ((d * x) * (c)⁻¹))) *
      ((1 + ((((-1) * d) * x) * (c)⁻¹)))) := by
    field_simp
    first
      | ring1
      | linear_combination (1) * q1
      | linear_combination (-1) * q1
      | linear_combination (1) * q2
      | linear_combination (-1) * q2
      | linear_combination (1) * q3
      | linear_combination (-1) * q3
      | linear_combination (1) * q4
      | linear_combination (-1) * q4
      | linear_combination (1) * q5
      | linear_combination (-1) * q5
      | linear_combination (1) * q6
      | linear_combination (-1) * q6
      | grind
  obtain ⟨sk0, sg0⟩ := L.take_conjugates J (a := 1) (z := ((d * x) * (c)⁻¹)) (p := p) (.inr J.one)
      (by ring1) (by
      first | ring1 | (field_simp; done) | (field_simp; ring1) | grind) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right) sc0 (by grind) (by grind) (by grind)
  rw [sg0]
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) (n) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) (n) (P.pow ((1 + ((d * x) * (c)⁻¹))) (n)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have dv01 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) (p) := by grind
  have v01 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) (p) (P.pow ((1 + ((d * x) * (c)⁻¹))) (p)) :=
      ⟨dv01, rfl⟩
  have nv01 := v01.ne_zero L
  obtain ⟨d1, w1⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (n + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  obtain ⟨d2, w2⟩ := (v00.add L v01).congr (b := (n + p)) (by push_cast; ring)
  have d3 := v01.1
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((c + (d * x))) (n) (P.pow ((c + (d * x))) (n)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  obtain ⟨d5, w5⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (n + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((d * 1) * (c)⁻¹)) * ((1 + ((d * x) * (c)⁻¹)))⁻¹ :=
      logDeriv_eq_of_constant_multiple u0n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have c51 := L.pow.int_defined (c) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + n)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w5 ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    try simp only [w1, w2, w5, L.pow.pow_int, zpow_neg_one]
    simp only [z01, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm, inv_pow]
    try generalize P.pow v0b (n) = yv0 at *
    try generalize P.pow v0b (p) = yv1 at *
    try generalize P.pow u0b (n) = yv2 at *
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | (simp only [f0]; field_simp; done)
      | (simp only [f0]; field_simp; ring1)

theorem rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
      (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hc hx ⊢
  have hk1 : (∃ j : ℤ, env "n" = j) ∨ 0 < env "c" := by
    obtain ⟨_, q1, q2, q3, q4, q5, q6⟩ := hc
    exact q3.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨_, q1, q2, q3, q4, q5, q6⟩ := hc
  have ha : (∃ j : ℤ, p = j) ∨ 0 < a := q2
  have k1 : a + b * x ^ 2 = a * ((1 + d * x * c⁻¹) * (1 + -1 * d * x * c⁻¹)) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination x ^ 2 * q1
  obtain ⟨hD, hE⟩ := powDefined_conjugate_factors_real (E := E) (s := 2) two_pos ha (by field_simp; ring) k1
    (by grind)
  have k2 : c + d * x = c * (1 + d * x * c⁻¹) := by
    field_simp
  have hn := powDefined_of_mul_of_int_or_pos_real (E := E) (p := n) (by grind) hk1 k2
  exact ⟨hD, hE, hn⟩

theorem rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((-1) * (env "d")) * ((env "c"))⁻¹) (by grind)).const_add
        (1)).congr fun v => by
      slope_values [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads]) rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]))

theorem rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body F'
      [((.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "d") (.int (-1))))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  obtain ⟨hU, hV⟩ := hz
  obtain ⟨⟨hE, hN⟩, hT⟩ := hF
  have em : a * c⁻¹ + b * d⁻¹ * x = a * c⁻¹ + b * x * d⁻¹ := by ring
  rw [em]
  have ev : a + b * x ^ 2 = 1 * (c + d * x) * (a * c⁻¹ + b * x * d⁻¹) := by
    field_simp
    linear_combination -x * q2
  have t0 := L.pow.ne_zero _ _ hT
  have u0 := L.pow.ne_zero _ _ hU
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hV hV (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hT hT (by push_cast; ring)
  have ej : (a + b * x ^ 2) ^ j = (c + d * x) ^ j * (a * c⁻¹ + b * x * d⁻¹) ^ j := by
    rw [ev, one_mul, mul_zpow]
  obtain ⟨m4, g4⟩ := L.alg.add _ _ _ hN hU
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have s := logDeriv_of_eq_const_mul_product (u' := b * (2 * x ^ 1)) (v' := d) (w' := b * d⁻¹) t0 u0 v0 ev (by
      field_simp
      linear_combination -q2)
    linear_combination (p + -1 * j) * s
  · have n1 := L.pow_ne hU
    have n2 := L.pow_ne hV
    have n3 := zpow_ne_zero j u0
    have n4 := zpow_ne_zero j v0
    rw [g1, g2, g3, g4]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    generalize P.pow (c + d * x) p = y1 at *
    generalize P.pow (a * c⁻¹ + b * x * d⁻¹) p = y2 at *
    generalize (c + d * x) ^ j = y3 at *
    generalize (a * c⁻¹ + b * x * d⁻¹) ^ j = y4 at *
    field_simp

theorem rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hc hx ⊢
  have x0 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "a" ∨ ¬∃ j : ℤ, env "n" = j := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    exact q3.imp id fun h => h.imp (fun h => by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at h
      exact h) id
  have x1 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "c" ∨ ¬∃ j : ℤ, env "n" = j := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    exact q4.imp id fun h => h.imp (fun h => by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at h
      exact h) id
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have hN : (PowerExtension.realWithHeads E).powDefined (c + d * x) n := by grind
  have hT : (PowerExtension.realWithHeads E).powDefined (a + b * x ^ 2) p := by grind
  have ev : a + b * x ^ 2 = (c + d * x) * (a * c⁻¹ + b * x * d⁻¹) := by
    field_simp
    linear_combination -x * q2
  have t0 := ev ▸ L.pow.ne_zero _ _ hT
  have hi : (∃ j : ℤ, p = j) →
      (PowerExtension.realWithHeads E).powDefined (c + d * x) p ∧ (PowerExtension.realWithHeads E).powDefined
        (a * c⁻¹ + b * x * d⁻¹) p := fun h =>
    ⟨.inr ⟨left_ne_zero_of_mul t0, h⟩, .inr ⟨right_ne_zero_of_mul t0, h⟩⟩
  rcases hT with hT | ⟨-, h⟩
  · rcases hN with hN | ⟨-, hN⟩
    · exact ⟨.inl hN, .inl ((mul_pos_iff_of_pos_left hN).1 (ev ▸ hT))⟩
    · rcases x0 with h | a0 | h
      · exact hi h
      · rcases x1 with h | c0 | h
        · exact hi h
        · obtain ⟨hD, hE⟩ := powDefined_conjugate_factors_real (E := E) (p := p) (U := a + b * x ^ 2) (k := a)
            (D := 1 + d * x * c⁻¹) (F := 1 - d * x * c⁻¹) two_pos (.inr a0) (by ring) (by
              field_simp
              linear_combination x ^ 2 * q2) (.inl hT)
          refine ⟨?_, ?_⟩
          · rw [show c + d * x = c * (1 + d * x * c⁻¹) by field_simp]
            exact powDefined_mul_real (.inl c0) hD
          · rw [show a * c⁻¹ + b * x * d⁻¹ = a * c⁻¹ * (1 - d * x * c⁻¹) by
              field_simp
              linear_combination x * q2]
            exact powDefined_mul_real (.inl (mul_pos a0 (inv_pos.2 c0))) hE
        · exact absurd hN h
      · exact absurd hN h
  · exact hi h

theorem rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v =>
        by
      slope_values [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "b") * ((env "d"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "c"))⁻¹))).congr fun v => by
      slope_values [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads]) rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]))

/-- The integrand needs `a + b x² > 0`, and the result has an even root of `-a - b x²`. -/
theorem rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting_no_common_real_domain : rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting.NoCommonRealDomain rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, -⟩ := hO
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting])]; simp [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting])]; simp [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting])]; simp [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting]
  simp only [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting] at hF hR
  simp only [DefinedWithPowers, evalWithPowers, ha, hb, hx, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hR
  have h4 (k : ℤ) : (3 : ℝ) * 4⁻¹ ≠ k := fun h => by
    have h1 : 0 < k := by exact_mod_cast h ▸ (by norm_num : (0 : ℝ) < (3 : ℝ) * 4⁻¹)
    have h2 : k < 1 := by exact_mod_cast h ▸ (by norm_num : (3 : ℝ) * 4⁻¹ < (1 : ℝ))
    omega
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, h4] at hF hR
  linarith [hF.1, hR.1]

end OSR.Rubi
