module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 1.2.1.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewriting.conditions rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewriting.body rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewriting.result
      rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have e : c * (a + b * x + c * x ^ 2) = (b * 2⁻¹ + c * x) ^ 2 := by grind
  have u0 := L.ne_zero_of_root_ne_zero hF.1 hF.2
  have w0 : b * 2⁻¹ + c * x ≠ 0 := by grind
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewriting_holds_real : rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewriting.HoldsForAllExponents .real :=
  rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewriting_holds_of_laws (InterpretationLaws.real)

theorem rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewriting_holds_complex : rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewriting_holds_of_laws (InterpretationLaws.complex)

theorem rubi01_02_01_01Rule003QuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_01Rule003QuadraticPowerRewriting.conditions rubi01_02_01_01Rule003QuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.var "x"))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Rule003QuadraticPowerRewriting.conditions F' rubi01_02_01_01Rule003QuadraticPowerRewriting.result rubi01_02_01_01Rule003QuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_01Rule003QuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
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
  · linear_combination 1 * h5

theorem rubi01_02_01_01Rule003QuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_01Rule003QuadraticPowerRewriting.conditions rubi01_02_01_01Rule003QuadraticPowerRewriting.body rubi01_02_01_01Rule003QuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_01Rule003QuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_01Rule003QuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_01Rule003QuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [rubi01_02_01_01Rule003QuadraticPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_01Rule003QuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule003QuadraticPowerRewriting.heads rubi01_02_01_01Rule003QuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule003QuadraticPowerRewriting.heads]) rubi01_02_01_01Rule003QuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_01Rule003QuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_01Rule003QuadraticPowerRewriting]))

theorem rubi01_02_01_01Rule021QuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_01Rule021QuadraticPowerRewriting.conditions rubi01_02_01_01Rule021QuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))
        (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul
        (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))
        (.pow (.pow (.var "b") (.int 2)) (.int (-1))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Rule021QuadraticPowerRewriting.conditions F' rubi01_02_01_01Rule021QuadraticPowerRewriting.result rubi01_02_01_01Rule021QuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_01Rule021QuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : (((-1) * b ^ 2) * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((-1) * b ^ 2) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((b * x) + (c * (x) ^ 2)) = (((-1) * b ^ 2) * (c)⁻¹) *
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * c) * ((b * x) + (c * (x) ^ 2))) * ((b) ^ 2)⁻¹) =
      (((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((b * x) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined ((b * x) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((b * x) + (c * (x) ^ 2))) (p) * (P.pow
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) (p))⁻¹ * P.pow
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) (p) = P.pow
      (((b * x) + (c * (x) ^ 2))) (p) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((((-1) * c) * ((b * 1) + (c * (2 * x ^ 1 * 1)))) * ((b) ^ 2)⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : (b) ^ 2 ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination p * l
  · linear_combination 1 * h5

theorem rubi01_02_01_01Rule021QuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule021QuadraticPowerRewriting.heads rubi01_02_01_01Rule021QuadraticPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule021QuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_01Rule021QuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_01Rule021QuadraticPowerRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < ((-1) * env "b" ^ 2) * (env "c")⁻¹ := by
    obtain ⟨q1, q2⟩ := hc
    exact q1.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_01Rule021QuadraticPowerRewriting] at h
      exact h)
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have e0 : ((b * x) + (c * (x) ^ 2)) = (((-1) * b ^ 2) * (c)⁻¹) *
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_02_01_01Rule021QuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_01Rule021QuadraticPowerRewriting.conditions rubi01_02_01_01Rule021QuadraticPowerRewriting.body rubi01_02_01_01Rule021QuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_01Rule021QuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_01Rule021QuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_01Rule021QuadraticPowerRewriting] at hv ⊢
      grind,
      (hasNonzeroDerivativeNear_trinomial (0) (b := ((-1) * (env "c")) * ((env "b"))⁻¹)
        (c := ((-1) * (env "c") ^ 2) * ((env "b") ^ 2)⁻¹) (by
      slope_values [rubi01_02_01_01Rule021QuadraticPowerRewriting] at hc
      grind) t).congr fun v => by
      slope_values [rubi01_02_01_01Rule021QuadraticPowerRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_01Rule021QuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule021QuadraticPowerRewriting.heads rubi01_02_01_01Rule021QuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule021QuadraticPowerRewriting.heads]) rubi01_02_01_01Rule021QuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_01Rule021QuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_01Rule021QuadraticPowerRewriting]))

theorem rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.conditions rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))
        (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul
        (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))
        (.pow (.pow (.var "b") (.int 2)) (.int (-1))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.conditions F' rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.result rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : (((-1) * b ^ 2) * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((-1) * b ^ 2) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((b * x) + (c * (x) ^ 2)) = (((-1) * b ^ 2) * (c)⁻¹) *
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * c) * ((b * x) + (c * (x) ^ 2))) * ((b) ^ 2)⁻¹) =
      (((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((b * x) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined ((b * x) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((b * x) + (c * (x) ^ 2))) (p) * (P.pow
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) (p))⁻¹ * P.pow
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) (p) = P.pow
      (((b * x) + (c * (x) ^ 2))) (p) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((((-1) * c) * ((b * 1) + (c * (2 * x ^ 1 * 1)))) * ((b) ^ 2)⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : (b) ^ 2 ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination p * l
  · linear_combination 1 * h5

theorem rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.heads rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < ((-1) * env "b" ^ 2) * (env "c")⁻¹ := by
    obtain ⟨q1, q2⟩ := hc
    exact q1.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting] at h
      exact h)
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have e0 : ((b * x) + (c * (x) ^ 2)) = (((-1) * b ^ 2) * (c)⁻¹) *
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.conditions rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.body rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting] at hv ⊢
      grind,
      (hasNonzeroDerivativeNear_trinomial (0) (b := ((-1) * (env "c")) * ((env "b"))⁻¹)
        (c := ((-1) * (env "c") ^ 2) * ((env "b") ^ 2)⁻¹) (by
      slope_values [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting] at hc
      grind) t).congr fun v => by
      slope_values [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.heads rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.heads]) rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting]))

end OSR.Rubi
