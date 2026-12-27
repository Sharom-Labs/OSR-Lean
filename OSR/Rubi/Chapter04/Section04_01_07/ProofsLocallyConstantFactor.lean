module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 4.1.7: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting.conditions rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b")
        (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting.conditions F' rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting.result rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (I.sin ((e + (f * x)))) ^ 2)) = (a) *
      ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (I.sin ((e + (f * x)))) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0
      (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2 *
      (I.root ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) 2)⁻¹ * I.root
      ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) 2 = I.root
      ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2 := by
    rw [mul_assoc, inv_mul_cancel₀ rv0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * (2 * I.sin ((e + (f * x))) ^ 1 *
      (I.cos (e + (f * x)) * (f * 1))))) (v' := ((b * (2 * I.sin ((e + (f * x))) ^ 1 *
      (I.cos (e + (f * x)) * (f * 1)))) * (a)⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination 2⁻¹ * l
  · linear_combination 1 * h5

theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting.heads rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting.heads], fun E _ => rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting] at h
      exact h)
  have u0 : (env "a" + (env "b" * ((FieldInterpretation.real.withHeadInterpretation E).sin ((env "e" + (env "f" * x)))) ^ 2)) ≠
      0 := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    refine add_mul_sin_sq_ne_zero_of_eventually_rootDefined (E := E) (hF.mono fun v hv => ?_) (by grind) (by grind) (by grind)
      (by grind)
    slope_values [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting] at hv
    change (FieldInterpretation.real.withHeadInterpretation E).rootDefined (_ + _ * (FieldInterpretation.real.withHeadInterpretation E).sin _ ^ 2) 2
    grind
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e0 : (a + (b * ((FieldInterpretation.real.withHeadInterpretation E).sin ((e + (f * x)))) ^ 2)) = (a) *
      ((1 + ((b * ((FieldInterpretation.real.withHeadInterpretation E).sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting.conditions rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting.body rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting] at hc'
  simp only [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_sin_sq ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := (env "b") * ((env "a"))⁻¹) (by
      slope_values [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting.heads rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting.heads]) rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting]))

theorem rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting.conditions rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b")
        (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting.conditions F' rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting.result
      rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1
      at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (I.sin ((e + (f * x)))) ^ 2)) = (a) *
      ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (I.sin ((e + (f * x)))) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0
      (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) 2 *
      (I.root ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2)⁻¹ *
      (I.root ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) 2)⁻¹ =
      (I.root ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * (2 * I.sin ((e + (f * x))) ^ 1 *
      (I.cos (e + (f * x)) * (f * 1))))) (v' := ((b * (2 * I.sin ((e + (f * x))) ^ 1 *
      (I.cos (e + (f * x)) * (f * 1)))) * (a)⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (1) * h5

theorem rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting.heads rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting .real :=
    by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting.heads], fun E _ => rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting_holds_of_laws
      (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1
      at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (a + (b * ((FieldInterpretation.real.withHeadInterpretation E).sin ((e + (f * x)))) ^ 2)) = (a) *
      ((1 + ((b * ((FieldInterpretation.real.withHeadInterpretation E).sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (b * ((FieldInterpretation.real.withHeadInterpretation E).sin ((e + (f * x)))) ^ 2)) ≠ 0 := L.ne_zero_of_root_ne_zero
      (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
    "x"
    rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting.conditions rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting.body rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting] at hc'
  simp only [rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_sin_sq ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := (env "b") * ((env "a"))⁻¹) (by
      slope_values [rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting.heads rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting
    .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting.heads]) rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting]))

end OSR.Rubi
