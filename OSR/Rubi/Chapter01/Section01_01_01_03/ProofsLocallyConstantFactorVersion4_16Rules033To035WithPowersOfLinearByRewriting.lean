module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 1.1.1.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.conditions rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))
        (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f"))
        (.var "x")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.conditions F' rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.result rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (((c * f) + ((-1) * d * e)) * (f)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : f ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((c * f) + ((-1) * d * e)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (c + (d * x)) = (((c * f) + ((-1) * d * e)) * (f)⁻¹) *
      ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * f) * (c + (d * x))) * (((d * e) + (((-1) * c) * f)))⁻¹) =
      (((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * x))) 2 := by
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
  have h5 : I.root ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) 2 * (I.root ((c + (d * x))) 2)⁻¹
      * (I.root ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) 2)⁻¹ =
      (I.root ((c + (d * x))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (d * 1)) (v' := ((((-1) * f) * (d * 1)) *
      (((d * e) + (((-1) * c) * f)))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((d * e) + (((-1) * c) * f)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * ((a + (b * x)))⁻¹ * (P.pow ((e + (f * x))) ((1 * (4)⁻¹)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((a + (b * x)))⁻¹ *
            (P.pow ((e + (f * x))) ((1 * (4)⁻¹)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((a + (b * x)))⁻¹ *
            (P.pow ((e + (f * x))) ((1 * (4)⁻¹)))⁻¹ * h5)

theorem rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.heads rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.heads], fun E _ => rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < ((env "c" * env "f") + ((-1) * env "d" * env "e")) *
      (env "f")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (c + (d * x)) = (((c * f) + ((-1) * d * e)) * (f)⁻¹) *
      ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.conditions rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.body rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting] at hc'
  simp only [rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (((-1) * (env "d")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹) (by
      slope_values [rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting] at hc
      grind)).const_add (((((-1) * (env "c")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹))).congr fun v => by
      slope_values [rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.heads rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.heads]) rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting]))

theorem rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.conditions rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))
        (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f"))
        (.var "x")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.conditions F' rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.result rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (((c * f) + ((-1) * d * e)) * (f)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : f ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((c * f) + ((-1) * d * e)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (c + (d * x)) = (((c * f) + ((-1) * d * e)) * (f)⁻¹) *
      ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * f) * (c + (d * x))) * (((d * e) + (((-1) * c) * f)))⁻¹) =
      (((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * x))) 2 := by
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
  have h5 : I.root ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) 2 * (I.root ((c + (d * x))) 2)⁻¹
      * (I.root ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) 2)⁻¹ =
      (I.root ((c + (d * x))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (d * 1)) (v' := ((((-1) * f) * (d * 1)) *
      (((d * e) + (((-1) * c) * f)))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((d * e) + (((-1) * c) * f)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * ((a + (b * x)))⁻¹ * (P.pow ((e + (f * x))) ((3 * (4)⁻¹)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((a + (b * x)))⁻¹ *
            (P.pow ((e + (f * x))) ((3 * (4)⁻¹)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((a + (b * x)))⁻¹ *
            (P.pow ((e + (f * x))) ((3 * (4)⁻¹)))⁻¹ * h5)

theorem rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.heads rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.heads], fun E _ => rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < ((env "c" * env "f") + ((-1) * env "d" * env "e")) *
      (env "f")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (c + (d * x)) = (((c * f) + ((-1) * d * e)) * (f)⁻¹) *
      ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.conditions rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.body rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting] at hc'
  simp only [rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (((-1) * (env "d")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹) (by
      slope_values [rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting] at hc
      grind)).const_add (((((-1) * (env "c")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹))).congr fun v => by
      slope_values [rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.heads rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.heads]) rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting]))

end OSR.Rubi
