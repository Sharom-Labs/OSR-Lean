module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.OffCutWeights

@[expose] public section

/-!
# Rubi section 4.1.1.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting.conditions rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))
        (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting.conditions F' rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting.result rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : ((a + b) : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * I.sin ((c + (d * x))))) = ((a + b)) *
      (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x)))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((a + (b * I.sin ((c + (d * x))))) * ((a + b))⁻¹) =
      ((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x))))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * I.sin ((c + (d * x))))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * I.sin ((c + (d * x)))))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((a + (b * I.sin ((c + (d * x)))))) 2 *
      (I.root (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x)))))) 2)⁻¹ * I.root
      (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x)))))) 2 = I.root
      ((a + (b * I.sin ((c + (d * x)))))) 2 := by
    rw [mul_assoc, inv_mul_cancel₀ rv0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * (I.cos (c + (d * x)) * (d * 1))))
      (v' := ((b * (I.cos (c + (d * x)) * (d * 1))) * ((a + b))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : (a + b) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination 2⁻¹ * l
  · linear_combination 1 * h5

theorem rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting.heads rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting.heads], fun E _ => rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (env "a" + env "b") := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting] at h
      exact h)
  have u0 : (env "a" + (env "b" * (FieldInterpretation.real.withHeadInterpretation E).sin ((env "c" + (env "d" * x))))) ≠ 0 :=
      by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    refine add_mul_sin_ne_zero_of_eventually_rootDefined (E := E) (hF.mono fun v hv => ?_) (by grind) (by grind) (by grind)
    slope_values [rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting] at hv
    change (FieldInterpretation.real.withHeadInterpretation E).rootDefined (_ + _ * (FieldInterpretation.real.withHeadInterpretation E).sin _) 2
    grind
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e0 : (a + (b * (FieldInterpretation.real.withHeadInterpretation E).sin ((c + (d * x))))) = ((a + b)) *
      (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * (FieldInterpretation.real.withHeadInterpretation E).sin ((c + (d * x)))))) :=
      by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting.conditions rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting.body rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting] at hc'
  simp only [rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_sin ((env "c")) (b := (env "d")) (by simp_all) t).const_mul
        (c := ((env "b") * (((env "a") + (env "b")))⁻¹)) (by
      slope_values [rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting] at hc
      grind)).const_add (((env "a") * (((env "a") + (env "b")))⁻¹))).congr fun v => by
      slope_values [rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting.heads rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting.heads]) rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting]))

theorem rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting.conditions rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))
        (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting.conditions F' rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting.result
      rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "osrIntegral1" = osrIntegral1
      at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : ((a + b) : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * I.sin ((c + (d * x))))) = ((a + b)) *
      (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x)))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((a + (b * I.sin ((c + (d * x))))) * ((a + b))⁻¹) =
      ((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x))))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * I.sin ((c + (d * x))))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * I.sin ((c + (d * x)))))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x)))))) 2 *
      (I.root ((a + (b * I.sin ((c + (d * x)))))) 2)⁻¹ *
      (I.root (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x)))))) 2)⁻¹ =
      (I.root ((a + (b * I.sin ((c + (d * x)))))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * (I.cos (c + (d * x)) * (d * 1))))
      (v' := ((b * (I.cos (c + (d * x)) * (d * 1))) * ((a + b))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : (a + b) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (1) * h5

theorem rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting.heads rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting .real :=
    by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting.heads], fun E _ => rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting_holds_of_laws
      (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (env "a" + env "b") := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "osrIntegral1" = osrIntegral1
      at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (a + (b * (FieldInterpretation.real.withHeadInterpretation E).sin ((c + (d * x))))) = ((a + b)) *
      (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * (FieldInterpretation.real.withHeadInterpretation E).sin ((c + (d * x)))))) :=
      by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (b * (FieldInterpretation.real.withHeadInterpretation E).sin ((c + (d * x))))) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind)
      (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
    "x"
    rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting.conditions rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting.body rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting] at hc'
  simp only [rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_sin ((env "c")) (b := (env "d")) (by simp_all) t).const_mul
        (c := ((env "b") * (((env "a") + (env "b")))⁻¹)) (by
      slope_values [rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting] at hc
      grind)).const_add (((env "a") * (((env "a") + (env "b")))⁻¹))).congr fun v => by
      slope_values [rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting.heads rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting
    .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting.heads]) rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting]))

end OSR.Rubi
