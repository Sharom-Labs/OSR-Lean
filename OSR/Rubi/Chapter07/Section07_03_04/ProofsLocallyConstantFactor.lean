module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 7.3.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01.conditions rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01.conditions F'
      rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01.result rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : (d : 𝕜) ≠ 0 := by simp_all
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d + (e * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((d + (e * (x) ^ 2))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) 2 * (I.root ((d + (e * (x) ^ 2))) 2)⁻¹ *
      (I.root ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) 2)⁻¹ = (I.root ((d + (e * (x) ^ 2))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (e * (2 * x ^ 1 * 1))) (v' := (((-1) * (c) ^ 2) * (2 * x ^ 1 * 1)))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (P.pow ((a + (b * I.fn .arctanh (((c * x))⁻¹)))) (p)) * h5
      | linear_combination (norm := (ring_nf; done)) (P.pow
        ((a + (b * I.fn .arctanh (((c * x))⁻¹)))) (p)) * h5
      | (simp only [mul_inv]; linear_combination (P.pow ((a + (b * I.fn .arctanh (((c * x))⁻¹))))
        (p)) * h5)

theorem rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x"
    rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01.conditions rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01.body
      rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01] at hc'
  simp only [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((-1) * ((env "c")) ^ 2)) (by
      slope_values [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01.heads rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01.heads])
      rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01]))

theorem rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01.conditions rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01.conditions F'
      rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01.result rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : (d : 𝕜) ≠ 0 := by simp_all
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d + (e * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((d + (e * (x) ^ 2))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) 2 * (I.root ((d + (e * (x) ^ 2))) 2)⁻¹ *
      (I.root ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) 2)⁻¹ = (I.root ((d + (e * (x) ^ 2))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (e * (2 * x ^ 1 * 1))) (v' := (((-1) * (c) ^ 2) * (2 * x ^ 1 * 1)))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (P.pow ((a + (b * I.fn .arctanh (((c * x))⁻¹)))) (p)) * (x)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (P.pow
        ((a + (b * I.fn .arctanh (((c * x))⁻¹)))) (p)) * (x)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (P.pow ((a + (b * I.fn .arctanh (((c * x))⁻¹))))
        (p)) * (x)⁻¹ * h5)

theorem rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x"
    rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01.conditions rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01.body
      rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01] at hc'
  simp only [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((-1) * ((env "c")) ^ 2)) (by
      slope_values [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01.heads rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01.heads])
      rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01]))

theorem rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.conditions rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.var "q"))]) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.conditions F' rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.result rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : (d : 𝕜) ≠ 0 := by simp_all
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d + (e * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have k1 : (d) = (d) := by first | rfl | grind | field_simp
  rw [← k1] at k0 e0
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((q + (1 * (2)⁻¹))) = j := by
    have : (∃ j : ℤ, ((q + (1 * (2)⁻¹))) = j) := by first | assumption | simp_all
    exact this
  obtain ⟨ru, rv, ru0, rv0, d1, h5⟩ := L.pow_eq_inverse_root_ratio_mul_pow (m := q) hj (by ring) (by grind) (hz0) k0 e0
  have l := logarithmic_derivative_eq_of_proportional (u' := (e * (2 * x ^ 1 * 1))) (v' := (((-1) * (c) ^ 2) * (2 * x ^ 1 * 1)))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (P.pow ((a + (b * I.fn .arctanh ((c * x))))) (p)) * h5

theorem rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads], fun E _ => rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "q" : ℝ) = j) ∨ 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q3
      slope_values [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.conditions rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.body rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hc'
  simp only [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((-1) * ((env "c")) ^ 2)) (by
      slope_values [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads]) rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting]))

theorem rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.conditions rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.var "q"))]) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.conditions F' rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.result rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : (d : 𝕜) ≠ 0 := by simp_all
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d + (e * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have k1 : (d) = (d) := by first | rfl | grind | field_simp
  rw [← k1] at k0 e0
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((q + (1 * (2)⁻¹))) = j := by
    have : (∃ j : ℤ, ((q + (1 * (2)⁻¹))) = j) := by first | assumption | simp_all
    exact this
  obtain ⟨ru, rv, ru0, rv0, d1, h5⟩ := L.pow_eq_inverse_root_ratio_mul_pow (m := q) hj (by ring) (by grind) (hz0) k0 e0
  have l := logarithmic_derivative_eq_of_proportional (u' := (e * (2 * x ^ 1 * 1))) (v' := (((-1) * (c) ^ 2) * (2 * x ^ 1 * 1)))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (P.pow (x) (m)) * (P.pow ((a + (b * I.fn .arctanh ((c * x))))) (p)) * h5

theorem rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads], fun E _ => rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "q" : ℝ) = j) ∨ 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q3
      slope_values [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.conditions rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.body rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hc'
  simp only [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((-1) * ((env "c")) ^ 2)) (by
      slope_values [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads]) rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting]))

end OSR.Rubi
