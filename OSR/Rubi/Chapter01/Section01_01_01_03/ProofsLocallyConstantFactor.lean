module

public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.NoCommonDomain
import Mathlib.Data.String.Basic
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.1.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.conditions rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.conditions F' rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.result rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m, env "n" =
      n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := q2.symm
  have h1 : P.powDefined (a + (b * x)) m := by grind
  have h2 : P.powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * K) (u' := (b * 1)) (v' := (d * 1))
    (z' := ((b * d) * (2 * x ^ 1 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.heads rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.heads], fun E _ => rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := q2.symm
  have h1 : (PowerExtension.realWithHeads E).powDefined (a + (b * x)) m := by grind
  have h2 : (PowerExtension.realWithHeads E).powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  exact powDefined_of_eq_product_real h1 h2 e0

theorem rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.conditions rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.body rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting] at hc'
  simp only [rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by slope_values [rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.heads rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.heads]) rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting]))

theorem rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.conditions rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.conditions F' rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.result rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m, env "n" =
      n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := q2.symm
  have h1 : P.powDefined (a + (b * x)) m := by grind
  have h2 : P.powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * K) (u' := (b * 1)) (v' := (d * 1))
    (z' := ((b * d) * (2 * x ^ 1 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.heads rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.heads], fun E _ => rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := q2.symm
  have h1 : (PowerExtension.realWithHeads E).powDefined (a + (b * x)) m := by grind
  have h2 : (PowerExtension.realWithHeads E).powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  exact powDefined_of_eq_product_real h1 h2 e0

theorem rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.conditions rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.body rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting] at hc'
  simp only [rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by slope_values [rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.heads rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.heads]) rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting]))

theorem rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.conditions rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))
        (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f"))
        (.var "x")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.conditions F' rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.result rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting] at hc hF hz ⊢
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

theorem rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.heads rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.heads], fun E _ => rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < ((env "c" * env "f") + ((-1) * env "d" * env "e")) *
      (env "f")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (c + (d * x)) = (((c * f) + ((-1) * d * e)) * (f)⁻¹) *
      ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.conditions rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.body rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting] at hc'
  simp only [rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (((-1) * (env "d")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹) (by
      slope_values [rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting] at hc
      grind)).const_add (((((-1) * (env "c")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹))).congr fun v => by
      slope_values [rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.heads rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.heads]) rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting]))

theorem rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.conditions rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))
        (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f"))
        (.var "x")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.conditions F' rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.result rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting] at hc hF hz ⊢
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

theorem rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.heads rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.heads], fun E _ => rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < ((env "c" * env "f") + ((-1) * env "d" * env "e")) *
      (env "f")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (c + (d * x)) = (((c * f) + ((-1) * d * e)) * (f)⁻¹) *
      ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.conditions rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.body rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting] at hc'
  simp only [rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (((-1) * (env "d")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹) (by
      slope_values [rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting] at hc
      grind)).const_add (((((-1) * (env "c")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹))).congr fun v => by
      slope_values [rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.heads rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.heads]) rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting]))

theorem rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.conditions rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.body F'
      [((.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")), (.pow (.int 2) (.int (-1))))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.conditions F' rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.result rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain q1 := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (b * x) = ((-1)) * ((((-1) * b) * x)) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (b * x) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((b * x)) 2 := by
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
  have h5 : I.root ((((-1) * b) * x)) 2 * (I.root ((b * x)) 2)⁻¹ * (I.root ((((-1) * b) * x)) 2)⁻¹ =
      (I.root ((b * x)) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * 1)) (v' := (((-1) * b) * 1)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (I.root ((e + (f * x))) 2) * (I.root ((c + (d * x))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (I.root ((e + (f * x))) 2) *
            (I.root ((c + (d * x))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (I.root ((e + (f * x))) 2) *
            (I.root ((c + (d * x))) 2)⁻¹ * h5)

theorem rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.conditions rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.body rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hc'
  simp only [rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((-1) * (env "b"))) (by
      slope_values [rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hc
      grind)).const_add (0)).congr fun v => by
      slope_values [rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.heads rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.heads]) rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting]))

theorem rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.conditions rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.conditions F' rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.result rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : ((((-1) * a * d) + (b * c)) * (b)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : b ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : (((-1) * a * d) + (b * c)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (c + (d * x)) = ((((-1) * a * d) + (b * c)) * (b)⁻¹) *
      ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) + (((b * d) * x) *
      (((b * c) + (((-1) * a) * d)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹) =
      (((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) + (((b * d) * x) *
      (((b * c) + (((-1) * a) * d)))⁻¹)) := by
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
  have h5 : I.root ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) +
      (((b * d) * x) * (((b * c) + (((-1) * a) * d)))⁻¹))) 2 * (I.root ((c + (d * x))) 2)⁻¹ *
      (I.root ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) +
      (((b * d) * x) * (((b * c) + (((-1) * a) * d)))⁻¹))) 2)⁻¹ = (I.root ((c + (d * x))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (d * 1)) (v' := ((b * (d * 1)) * (((b * c) + (((-1) * a) * d)))⁻¹))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((b * c) + (((-1) * a) * d)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ * (I.root ((e + (f * x))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((e + (f * x))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((e + (f * x))) 2)⁻¹ * h5)

theorem rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.heads rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.heads], fun E _ => rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((-1) * env "a" * env "d") + (env "b" * env "c")) *
      (env "b")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (c + (d * x)) = ((((-1) * a * d) + (b * c)) * (b)⁻¹) *
      ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) + (((b * d) * x) *
      (((b * c) + (((-1) * a) * d)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.conditions rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.body rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting] at hc'
  simp only [rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((env "b") * (env "d")) *
        ((((env "b") * (env "c")) + (((-1) * (env "a")) * (env "d"))))⁻¹) (by
      slope_values [rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting] at hc
      grind)).const_add ((((env "b") * (env "c")) * ((((env "b") * (env "c")) +
        (((-1) * (env "a")) * (env "d"))))⁻¹))).congr fun v => by
      slope_values [rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.heads rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.heads]) rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting]))

theorem rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.conditions rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.conditions F' rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.result rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : ((((-1) * a * f) + (b * e)) * (b)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : b ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : (((-1) * a * f) + (b * e)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (e + (f * x)) = ((((-1) * a * f) + (b * e)) * (b)⁻¹) *
      ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) + (((b * f) * x) *
      (((b * e) + (((-1) * a) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹) =
      (((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) + (((b * f) * x) *
      (((b * e) + (((-1) * a) * f)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (e + (f * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((e + (f * x))) 2 := by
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
  have h5 : I.root ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) +
      (((b * f) * x) * (((b * e) + (((-1) * a) * f)))⁻¹))) 2 * (I.root ((e + (f * x))) 2)⁻¹ *
      (I.root ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) +
      (((b * f) * x) * (((b * e) + (((-1) * a) * f)))⁻¹))) 2)⁻¹ = (I.root ((e + (f * x))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (f * 1)) (v' := ((b * (f * 1)) * (((b * e) + (((-1) * a) * f)))⁻¹))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((b * e) + (((-1) * a) * f)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ * (I.root ((c + (d * x))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((c + (d * x))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((c + (d * x))) 2)⁻¹ * h5)

theorem rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.heads rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.heads], fun E _ => rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((-1) * env "a" * env "f") + (env "b" * env "e")) *
      (env "b")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (e + (f * x)) = ((((-1) * a * f) + (b * e)) * (b)⁻¹) *
      ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) + (((b * f) * x) *
      (((b * e) + (((-1) * a) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (e + (f * x)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.conditions rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.body rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting] at hc'
  simp only [rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((env "b") * (env "f")) *
        ((((env "b") * (env "e")) + (((-1) * (env "a")) * (env "f"))))⁻¹) (by
      slope_values [rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting] at hc
      grind)).const_add ((((env "b") * (env "e")) * ((((env "b") * (env "e")) +
        (((-1) * (env "a")) * (env "f"))))⁻¹))).congr fun v => by
      slope_values [rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.heads rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.heads]) rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting]))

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
theorem rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.heads rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting.heads]) rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_branch_cuts_thin_complex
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
theorem rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.heads rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting.heads]) rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_01_03Version4_16Rule035OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting]))

theorem rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.conditions rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.body F'
      [((.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")), (.pow (.int 2) (.int (-1))))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.conditions F' rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.result rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain q1 := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (b * x) = ((-1)) * ((((-1) * b) * x)) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (b * x) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((b * x)) 2 := by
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
  have h5 : I.root ((((-1) * b) * x)) 2 * (I.root ((b * x)) 2)⁻¹ * (I.root ((((-1) * b) * x)) 2)⁻¹ =
      (I.root ((b * x)) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * 1)) (v' := (((-1) * b) * 1)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (I.root ((e + (f * x))) 2) * (I.root ((c + (d * x))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (I.root ((e + (f * x))) 2) *
            (I.root ((c + (d * x))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (I.root ((e + (f * x))) 2) *
            (I.root ((c + (d * x))) 2)⁻¹ * h5)

theorem rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.conditions rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.body rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hc'
  simp only [rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((-1) * (env "b"))) (by
      slope_values [rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hc
      grind)).const_add (0)).congr fun v => by
      slope_values [rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.heads rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.heads]) rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting]))

theorem rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting.conditions rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting.conditions F' rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting.result rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : ((((-1) * a * d) + (b * c)) * (b)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : b ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : (((-1) * a * d) + (b * c)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (c + (d * x)) = ((((-1) * a * d) + (b * c)) * (b)⁻¹) *
      ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) + (((b * d) * x) *
      (((b * c) + (((-1) * a) * d)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹) =
      (((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) + (((b * d) * x) *
      (((b * c) + (((-1) * a) * d)))⁻¹)) := by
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
  have h5 : I.root ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) +
      (((b * d) * x) * (((b * c) + (((-1) * a) * d)))⁻¹))) 2 * (I.root ((c + (d * x))) 2)⁻¹ *
      (I.root ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) +
      (((b * d) * x) * (((b * c) + (((-1) * a) * d)))⁻¹))) 2)⁻¹ = (I.root ((c + (d * x))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (d * 1)) (v' := ((b * (d * 1)) * (((b * c) + (((-1) * a) * d)))⁻¹))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((b * c) + (((-1) * a) * d)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ * (I.root ((e + (f * x))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((e + (f * x))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((e + (f * x))) 2)⁻¹ * h5)

theorem rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting.heads rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting.heads], fun E _ => rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((-1) * env "a" * env "d") + (env "b" * env "c")) *
      (env "b")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (c + (d * x)) = ((((-1) * a * d) + (b * c)) * (b)⁻¹) *
      ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) + (((b * d) * x) *
      (((b * c) + (((-1) * a) * d)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting.conditions rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting.body rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting] at hc'
  simp only [rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((env "b") * (env "d")) *
        ((((env "b") * (env "c")) + (((-1) * (env "a")) * (env "d"))))⁻¹) (by
      slope_values [rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting] at hc
      grind)).const_add ((((env "b") * (env "c")) * ((((env "b") * (env "c")) +
        (((-1) * (env "a")) * (env "d"))))⁻¹))).congr fun v => by
      slope_values [rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting.heads rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting.heads]) rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_01_03Version4_16Rule047OneOverThreeSqrtsOfLinearRewriting]))

theorem rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting.conditions rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting.conditions F' rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting.result rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : ((((-1) * a * f) + (b * e)) * (b)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : b ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : (((-1) * a * f) + (b * e)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (e + (f * x)) = ((((-1) * a * f) + (b * e)) * (b)⁻¹) *
      ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) + (((b * f) * x) *
      (((b * e) + (((-1) * a) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹) =
      (((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) + (((b * f) * x) *
      (((b * e) + (((-1) * a) * f)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (e + (f * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((e + (f * x))) 2 := by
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
  have h5 : I.root ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) +
      (((b * f) * x) * (((b * e) + (((-1) * a) * f)))⁻¹))) 2 * (I.root ((e + (f * x))) 2)⁻¹ *
      (I.root ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) +
      (((b * f) * x) * (((b * e) + (((-1) * a) * f)))⁻¹))) 2)⁻¹ = (I.root ((e + (f * x))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (f * 1)) (v' := ((b * (f * 1)) * (((b * e) + (((-1) * a) * f)))⁻¹))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((b * e) + (((-1) * a) * f)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ * (I.root ((c + (d * x))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((c + (d * x))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((c + (d * x))) 2)⁻¹ * h5)

theorem rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting.heads rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting.heads], fun E _ => rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((-1) * env "a" * env "f") + (env "b" * env "e")) *
      (env "b")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (e + (f * x)) = ((((-1) * a * f) + (b * e)) * (b)⁻¹) *
      ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) + (((b * f) * x) *
      (((b * e) + (((-1) * a) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (e + (f * x)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting.conditions rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting.body rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting] at hc'
  simp only [rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((env "b") * (env "f")) *
        ((((env "b") * (env "e")) + (((-1) * (env "a")) * (env "f"))))⁻¹) (by
      slope_values [rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting] at hc
      grind)).const_add ((((env "b") * (env "e")) * ((((env "b") * (env "e")) +
        (((-1) * (env "a")) * (env "f"))))⁻¹))).congr fun v => by
      slope_values [rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting.heads rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting.heads]) rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_01_03Version4_16Rule048OneOverThreeSqrtsOfLinearRewriting]))

theorem rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.conditions rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.var "x"))
        (.pow (.var "e") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.conditions F' rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.result rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) (I.root ((1 + ((d * x) * (c)⁻¹))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerEquals P ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) (I.root ((1 + ((f * x) * (e)⁻¹))) 2) :=
      ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have e0 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((e + (f * x))) 2 := by grind
  have u0n : (e + (f * x)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P ((e + (f * x))) ((2)⁻¹) (I.root ((e + (f * x))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((f * 1)) * ((e + (f * x)))⁻¹ = (((f * 1) * (e)⁻¹)) * ((1 + ((f * x) * (e)⁻¹)))⁻¹ :=
      logDeriv_eq_of_constant_multiple u0n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru1 : I.rootDefined ((c + (d * x))) 2 := by grind
  have u1n : (c + (d * x)) ≠ 0 := by
    rw [e1]
    simp_all
  have u10 : PowerEquals P ((c + (d * x))) ((2)⁻¹) (I.root ((c + (d * x))) 2) :=
      ⟨L.root_pow _ _ ru1 u1n, L.pow_half _ u1n⟩
  have nu10 := u10.ne_zero L
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have l1 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((d * 1) * (c)⁻¹)) * ((1 + ((d * x) * (c)⁻¹)))⁻¹ :=
      logDeriv_eq_of_constant_multiple u1n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((2)⁻¹) * l0 + (((-1) * (2)⁻¹)) * l1
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (e + (f * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    generalize (1 + ((f * x) * (e)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    generalize I.root v0b 2 = yv0 at *
    generalize I.root v1b 2 = yv1 at *
    generalize I.root u0b 2 = yv2 at *
    generalize I.root u1b 2 = yv3 at *
    obtain rfl := sq0
    obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.heads rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.heads], fun E _ => rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at h
      exact h)
  have hk1 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "e" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q3
      slope_values [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at h
      exact h)
  have u1 : (env "e" + (env "f" * x)) ≠ 0 := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    refine (InterpretationLawsNearPoint.realWithHeads E).linear_base_ne_zero_of_eventually_defined (a := env "e") (b := env "f")
      (f := fun x => (env "e" + (env "f" * x))) (hF.mono fun v hv => ?_)
      (fun y => by ring) (by grind)
    slope_values [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hv
    exact (by grind)
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := by first | exact L.ne_zero_of_root_ne_zero (by grind) (by grind) | grind
  have e1 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  refine ⟨?_, ?_⟩
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk0 e0
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u1) hk1 e1

theorem rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.conditions rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.body rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hc'
  simp only [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "f") * ((env "e"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.heads rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.heads]) rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting]))

theorem rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting.body F'
      [((.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))),
        (.pow (.int 2) (.int (-1)))), ((.app2 .mul (.app2 .mul (.var "b")
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting.conditions F' rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting.result rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have kn0 : ((((-1) * a) * d) + (b * c)) ≠ 0 := by
    first
      | exact fun h => q2 (by rw [h, zero_mul])
      | grind
  have kd0 : b ≠ 0 := by first | exact fun h => q2 (by rw [h, inv_zero, mul_zero]) | grind
  have kn1 : ((((-1) * a) * f) + (b * e)) ≠ 0 := by
    first
      | exact fun h => q4 (by rw [h, zero_mul])
      | grind
  have kd1 : b ≠ 0 := by first | exact fun h => q4 (by rw [h, inv_zero, mul_zero]) | grind
  have hD0 : ((b * c) + (((-1) * a) * d)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have hD1 : ((b * e) + (((-1) * a) * f)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have oh0 : (((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) +
      (((b * f) * x) * (((b * e) + (((-1) * a) * f)))⁻¹)) =
      ((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh0]
  have oh1 : (((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) +
      (((b * d) * x) * (((b * c) + (((-1) * a) * d)))⁻¹)) =
      ((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh1]
  have dv00 : P.powDefined (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) ((2)⁻¹) := by
      grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) ((2)⁻¹)
      (I.root (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) ((2)⁻¹) := by
      grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerEquals P (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) ((2)⁻¹)
      (I.root (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) 2) :=
      ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have e0 : (e + (f * x)) = (((b * e) + (((-1) * a) * f)) * (b)⁻¹) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) := by
    first | done | exact (by
      have h := mul_inv_cancel₀ hD1; have h1 := mul_inv_cancel₀ kd0
      linear_combination (-((e + (f * x))) * b * (b)⁻¹) * h - ((e + (f * x))) * h1)
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((e + (f * x))) 2 := by grind
  have u0n : (e + (f * x)) ≠ 0 := by
    rw [e0]
    first
      | exact mul_ne_zero (mul_ne_zero (by assumption) (inv_ne_zero (by assumption)))
            (by assumption)
      | simp_all
  have u00 : PowerEquals P ((e + (f * x))) ((2)⁻¹) (I.root ((e + (f * x))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((f * 1)) * ((e + (f * x)))⁻¹ = (((b * (f * 1)) * (((b * e) + (((-1) * a) * f)))⁻¹)) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹))⁻¹ := logDeriv_eq_of_constant_multiple u0n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (c + (d * x)) = (((b * c) + (((-1) * a) * d)) * (b)⁻¹) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) := by
    first | done | exact (by
      have h := mul_inv_cancel₀ hD0; have h1 := mul_inv_cancel₀ kd0
      linear_combination (-((c + (d * x))) * b * (b)⁻¹) * h - ((c + (d * x))) * h1)
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru1 : I.rootDefined ((c + (d * x))) 2 := by grind
  have u1n : (c + (d * x)) ≠ 0 := by
    rw [e1]
    first
      | exact mul_ne_zero (mul_ne_zero (by assumption) (inv_ne_zero (by assumption)))
            (by assumption)
      | simp_all
  have u10 : PowerEquals P ((c + (d * x))) ((2)⁻¹) (I.root ((c + (d * x))) 2) :=
      ⟨L.root_pow _ _ ru1 u1n, L.pow_half _ u1n⟩
  have nu10 := u10.ne_zero L
  have l1 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((b * (d * 1)) * (((b * c) + (((-1) * a) * d)))⁻¹)) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹))⁻¹ := logDeriv_eq_of_constant_multiple u1n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((2)⁻¹) * l0 + (((-1) * (2)⁻¹)) * l1
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    generalize ((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹) = v0b at *
    generalize ((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹) = v1b at *
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (e + (f * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root v1b 2 = yv1 at *
    try generalize I.root u0b 2 = yv2 at *
    try generalize I.root u1b 2 = yv3 at *
    try obtain rfl := sq0
    try obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting.heads rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting.heads], fun E _ => rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((((-1) * env "a") * env "d") + (env "b" * env "c"))
      * (env "b")⁻¹) := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting] at h
      exact h)
  have hk1 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((((-1) * env "a") * env "f") + (env "b" * env "e"))
      * (env "b")⁻¹) := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q3
      slope_values [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting] at h
      exact h)
  have u1 : (env "e" + (env "f" * x)) ≠ 0 := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    refine (InterpretationLawsNearPoint.realWithHeads E).linear_base_ne_zero_of_eventually_defined (a := env "e") (b := env "f")
      (f := fun x => (env "e" + (env "f" * x))) (hF.mono fun v hv => ?_)
      (fun y => by ring) (by grind)
    slope_values [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting] at hv
    exact (by grind)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have kn0 : ((((-1) * a) * d) + (b * c)) ≠ 0 := by
    first
      | exact fun h => q2 (by rw [h, zero_mul])
      | grind
  have kd0 : b ≠ 0 := by first | exact fun h => q2 (by rw [h, inv_zero, mul_zero]) | grind
  have kn1 : ((((-1) * a) * f) + (b * e)) ≠ 0 := by
    first
      | exact fun h => q4 (by rw [h, zero_mul])
      | grind
  have kd1 : b ≠ 0 := by first | exact fun h => q4 (by rw [h, inv_zero, mul_zero]) | grind
  have hD0 : ((b * c) + (((-1) * a) * d)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have hD1 : ((b * e) + (((-1) * a) * f)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have e0 : (c + (d * x)) = ((((((-1) * a) * d) + (b * c)) * (b)⁻¹)) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) := by
    first
      | (rw [show ((((-1) * a) * d) + (b * c)) = ((b * c) + (((-1) * a) * d)) by ring]; field_simp;
            done)
      | (rw [show ((((-1) * a) * d) + (b * c)) = ((b * c) + (((-1) * a) * d)) by ring]; field_simp;
            ring1)
      | grind
      | (field_simp; ring1)
      | (field_simp; grind)
      | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := by first | exact L.ne_zero_of_root_ne_zero (by grind) (by grind) | grind
  have e1 : (e + (f * x)) = ((((((-1) * a) * f) + (b * e)) * (b)⁻¹)) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) := by
    first
      | (rw [show ((((-1) * a) * f) + (b * e)) = ((b * e) + (((-1) * a) * f)) by ring]; field_simp;
            done)
      | (rw [show ((((-1) * a) * f) + (b * e)) = ((b * e) + (((-1) * a) * f)) by ring]; field_simp;
            ring1)
      | grind
      | (field_simp; ring1)
      | (field_simp; grind)
      | (field_simp; done)
  refine ⟨?_, ?_⟩
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk0 e0
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u1) hk1 e1

theorem rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting.body rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting] at hc'
  simp only [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "b") * (env "d") *
        ((((env "b") * (env "c")) + (((-1) * (env "a")) * (env "d"))))⁻¹) (by grind)).const_add
        ((env "b") * (env "c") * ((((env "b") * (env "c")) +
        (((-1) * (env "a")) * (env "d"))))⁻¹)).congr fun v => by
      slope_values [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "b") * (env "f") *
        ((((env "b") * (env "e")) + (((-1) * (env "a")) * (env "f"))))⁻¹) (by grind)).const_add
        ((env "b") * (env "e") * ((((env "b") * (env "e")) +
        (((-1) * (env "a")) * (env "f"))))⁻¹)).congr fun v => by
      slope_values [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting.heads rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting.heads]) rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting]))

theorem rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.var "x"))
        (.pow (.var "e") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.conditions F' rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.result rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) (I.root ((1 + ((d * x) * (c)⁻¹))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerEquals P ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) (I.root ((1 + ((f * x) * (e)⁻¹))) 2) :=
      ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((c + (d * x))) 2 := by grind
  have u0n : (c + (d * x)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P ((c + (d * x))) ((2)⁻¹) (I.root ((c + (d * x))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((d * 1) * (c)⁻¹)) * ((1 + ((d * x) * (c)⁻¹)))⁻¹ :=
      logDeriv_eq_of_constant_multiple u0n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru1 : I.rootDefined ((e + (f * x))) 2 := by grind
  have u1n : (e + (f * x)) ≠ 0 := by
    rw [e1]
    simp_all
  have u10 : PowerEquals P ((e + (f * x))) ((2)⁻¹) (I.root ((e + (f * x))) 2) :=
      ⟨L.root_pow _ _ ru1 u1n, L.pow_half _ u1n⟩
  have nu10 := u10.ne_zero L
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have l1 : ((f * 1)) * ((e + (f * x)))⁻¹ = (((f * 1) * (e)⁻¹)) * ((1 + ((f * x) * (e)⁻¹)))⁻¹ :=
      logDeriv_eq_of_constant_multiple u1n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0 + (((-1) * (2)⁻¹)) * l1
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (e + (f * x)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    generalize (1 + ((f * x) * (e)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    generalize I.root v0b 2 = yv0 at *
    generalize I.root v1b 2 = yv1 at *
    generalize I.root u0b 2 = yv2 at *
    generalize I.root u1b 2 = yv3 at *
    obtain rfl := sq0
    obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.heads rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.heads], fun E _ => rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at h
      exact h)
  have hk1 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "e" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q3
      slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at h
      exact h)
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := by first | exact L.ne_zero_of_root_ne_zero (by grind) (by grind) | grind
  have e1 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u1 : (e + (f * x)) ≠ 0 := by first | exact L.ne_zero_of_root_ne_zero (by grind) (by grind) | grind
  refine ⟨?_, ?_⟩
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk0 e0
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u1) hk1 e1

theorem rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.body rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hc'
  simp only [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "f") * ((env "e"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.heads rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.heads]) rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting]))

theorem rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.conditions rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.var "x"))
        (.pow (.var "e") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.conditions F' rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.result rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) (I.root ((1 + ((d * x) * (c)⁻¹))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerEquals P ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) (I.root ((1 + ((f * x) * (e)⁻¹))) 2) :=
      ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have e0 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((e + (f * x))) 2 := by grind
  have u0n : (e + (f * x)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P ((e + (f * x))) ((2)⁻¹) (I.root ((e + (f * x))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((f * 1)) * ((e + (f * x)))⁻¹ = (((f * 1) * (e)⁻¹)) * ((1 + ((f * x) * (e)⁻¹)))⁻¹ :=
      logDeriv_eq_of_constant_multiple u0n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru1 : I.rootDefined ((c + (d * x))) 2 := by grind
  have u1n : (c + (d * x)) ≠ 0 := by
    rw [e1]
    simp_all
  have u10 : PowerEquals P ((c + (d * x))) ((2)⁻¹) (I.root ((c + (d * x))) 2) :=
      ⟨L.root_pow _ _ ru1 u1n, L.pow_half _ u1n⟩
  have nu10 := u10.ne_zero L
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have l1 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((d * 1) * (c)⁻¹)) * ((1 + ((d * x) * (c)⁻¹)))⁻¹ :=
      logDeriv_eq_of_constant_multiple u1n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((2)⁻¹) * l0 + (((-1) * (2)⁻¹)) * l1
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (e + (f * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    generalize (1 + ((f * x) * (e)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    generalize I.root v0b 2 = yv0 at *
    generalize I.root v1b 2 = yv1 at *
    generalize I.root u0b 2 = yv2 at *
    generalize I.root u1b 2 = yv3 at *
    obtain rfl := sq0
    obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.heads rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.heads], fun E _ => rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at h
      exact h)
  have hk1 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "e" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q3
      slope_values [rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at h
      exact h)
  have u1 : (env "e" + (env "f" * x)) ≠ 0 := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    refine (InterpretationLawsNearPoint.realWithHeads E).linear_base_ne_zero_of_eventually_defined (a := env "e") (b := env "f")
      (f := fun x => (env "e" + (env "f" * x))) (hF.mono fun v hv => ?_)
      (fun y => by ring) (by grind)
    slope_values [rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hv
    exact (by grind)
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := by first | exact L.ne_zero_of_root_ne_zero (by grind) (by grind) | grind
  have e1 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  refine ⟨?_, ?_⟩
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk0 e0
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u1) hk1 e1

theorem rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.conditions rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.body rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hc'
  simp only [rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "f") * ((env "e"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.heads rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.heads]) rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_01_03Version4_16Rule038SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting]))

theorem rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.body F'
      [((.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))),
        (.pow (.int 2) (.int (-1)))), ((.app2 .mul (.app2 .mul (.var "b")
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.conditions F' rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.result rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have kn0 : ((((-1) * a) * d) + (b * c)) ≠ 0 := by
    first
      | exact fun h => q2 (by rw [h, zero_mul])
      | grind
  have kd0 : b ≠ 0 := by first | exact fun h => q2 (by rw [h, inv_zero, mul_zero]) | grind
  have kn1 : ((((-1) * a) * f) + (b * e)) ≠ 0 := by
    first
      | exact fun h => q4 (by rw [h, zero_mul])
      | grind
  have kd1 : b ≠ 0 := by first | exact fun h => q4 (by rw [h, inv_zero, mul_zero]) | grind
  have hD0 : ((b * c) + (((-1) * a) * d)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have hD1 : ((b * e) + (((-1) * a) * f)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have oh0 : (((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) +
      (((b * f) * x) * (((b * e) + (((-1) * a) * f)))⁻¹)) =
      ((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh0]
  have oh1 : (((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) +
      (((b * d) * x) * (((b * c) + (((-1) * a) * d)))⁻¹)) =
      ((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh1]
  have dv00 : P.powDefined (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) ((2)⁻¹) := by
      grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) ((2)⁻¹)
      (I.root (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) ((2)⁻¹) := by
      grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerEquals P (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) ((2)⁻¹)
      (I.root (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) 2) :=
      ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have e0 : (e + (f * x)) = (((b * e) + (((-1) * a) * f)) * (b)⁻¹) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) := by
    first | done | exact (by
      have h := mul_inv_cancel₀ hD1; have h1 := mul_inv_cancel₀ kd0
      linear_combination (-((e + (f * x))) * b * (b)⁻¹) * h - ((e + (f * x))) * h1)
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((e + (f * x))) 2 := by grind
  have u0n : (e + (f * x)) ≠ 0 := by
    rw [e0]
    first
      | exact mul_ne_zero (mul_ne_zero (by assumption) (inv_ne_zero (by assumption)))
            (by assumption)
      | simp_all
  have u00 : PowerEquals P ((e + (f * x))) ((2)⁻¹) (I.root ((e + (f * x))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((f * 1)) * ((e + (f * x)))⁻¹ = (((b * (f * 1)) * (((b * e) + (((-1) * a) * f)))⁻¹)) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹))⁻¹ := logDeriv_eq_of_constant_multiple u0n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (c + (d * x)) = (((b * c) + (((-1) * a) * d)) * (b)⁻¹) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) := by
    first | done | exact (by
      have h := mul_inv_cancel₀ hD0; have h1 := mul_inv_cancel₀ kd0
      linear_combination (-((c + (d * x))) * b * (b)⁻¹) * h - ((c + (d * x))) * h1)
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru1 : I.rootDefined ((c + (d * x))) 2 := by grind
  have u1n : (c + (d * x)) ≠ 0 := by
    rw [e1]
    first
      | exact mul_ne_zero (mul_ne_zero (by assumption) (inv_ne_zero (by assumption)))
            (by assumption)
      | simp_all
  have u10 : PowerEquals P ((c + (d * x))) ((2)⁻¹) (I.root ((c + (d * x))) 2) :=
      ⟨L.root_pow _ _ ru1 u1n, L.pow_half _ u1n⟩
  have nu10 := u10.ne_zero L
  have l1 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((b * (d * 1)) * (((b * c) + (((-1) * a) * d)))⁻¹)) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹))⁻¹ := logDeriv_eq_of_constant_multiple u1n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((2)⁻¹) * l0 + (((-1) * (2)⁻¹)) * l1
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    generalize ((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹) = v0b at *
    generalize ((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹) = v1b at *
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (e + (f * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root v1b 2 = yv1 at *
    try generalize I.root u0b 2 = yv2 at *
    try generalize I.root u1b 2 = yv3 at *
    try obtain rfl := sq0
    try obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.heads rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.heads], fun E _ => rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((((-1) * env "a") * env "d") + (env "b" * env "c"))
      * (env "b")⁻¹) := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at h
      exact h)
  have hk1 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((((-1) * env "a") * env "f") + (env "b" * env "e"))
      * (env "b")⁻¹) := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q3
      slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at h
      exact h)
  have u1 : (env "e" + (env "f" * x)) ≠ 0 := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    refine (InterpretationLawsNearPoint.realWithHeads E).linear_base_ne_zero_of_eventually_defined (a := env "e") (b := env "f")
      (f := fun x => (env "e" + (env "f" * x))) (hF.mono fun v hv => ?_)
      (fun y => by ring) (by grind)
    slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at hv
    exact (by grind)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have kn0 : ((((-1) * a) * d) + (b * c)) ≠ 0 := by
    first
      | exact fun h => q2 (by rw [h, zero_mul])
      | grind
  have kd0 : b ≠ 0 := by first | exact fun h => q2 (by rw [h, inv_zero, mul_zero]) | grind
  have kn1 : ((((-1) * a) * f) + (b * e)) ≠ 0 := by
    first
      | exact fun h => q4 (by rw [h, zero_mul])
      | grind
  have kd1 : b ≠ 0 := by first | exact fun h => q4 (by rw [h, inv_zero, mul_zero]) | grind
  have hD0 : ((b * c) + (((-1) * a) * d)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have hD1 : ((b * e) + (((-1) * a) * f)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have e0 : (c + (d * x)) = ((((((-1) * a) * d) + (b * c)) * (b)⁻¹)) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) := by
    first
      | (rw [show ((((-1) * a) * d) + (b * c)) = ((b * c) + (((-1) * a) * d)) by ring]; field_simp;
            done)
      | (rw [show ((((-1) * a) * d) + (b * c)) = ((b * c) + (((-1) * a) * d)) by ring]; field_simp;
            ring1)
      | grind
      | (field_simp; ring1)
      | (field_simp; grind)
      | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := by first | exact L.ne_zero_of_root_ne_zero (by grind) (by grind) | grind
  have e1 : (e + (f * x)) = ((((((-1) * a) * f) + (b * e)) * (b)⁻¹)) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) := by
    first
      | (rw [show ((((-1) * a) * f) + (b * e)) = ((b * e) + (((-1) * a) * f)) by ring]; field_simp;
            done)
      | (rw [show ((((-1) * a) * f) + (b * e)) = ((b * e) + (((-1) * a) * f)) by ring]; field_simp;
            ring1)
      | grind
      | (field_simp; ring1)
      | (field_simp; grind)
      | (field_simp; done)
  refine ⟨?_, ?_⟩
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk0 e0
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u1) hk1 e1

theorem rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.body rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at hc'
  simp only [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "b") * (env "d") *
        ((((env "b") * (env "c")) + (((-1) * (env "a")) * (env "d"))))⁻¹) (by grind)).const_add
        ((env "b") * (env "c") * ((((env "b") * (env "c")) +
        (((-1) * (env "a")) * (env "d"))))⁻¹)).congr fun v => by
      slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "b") * (env "f") *
        ((((env "b") * (env "e")) + (((-1) * (env "a")) * (env "f"))))⁻¹) (by grind)).const_add
        ((env "b") * (env "e") * ((((env "b") * (env "e")) +
        (((-1) * (env "a")) * (env "f"))))⁻¹)).congr fun v => by
      slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.heads rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.heads]) rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting]))

theorem rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.var "x"))
        (.pow (.var "e") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.conditions F' rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.result rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) (I.root ((1 + ((d * x) * (c)⁻¹))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerEquals P ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) (I.root ((1 + ((f * x) * (e)⁻¹))) 2) :=
      ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((c + (d * x))) 2 := by grind
  have u0n : (c + (d * x)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P ((c + (d * x))) ((2)⁻¹) (I.root ((c + (d * x))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((d * 1) * (c)⁻¹)) * ((1 + ((d * x) * (c)⁻¹)))⁻¹ :=
      logDeriv_eq_of_constant_multiple u0n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru1 : I.rootDefined ((e + (f * x))) 2 := by grind
  have u1n : (e + (f * x)) ≠ 0 := by
    rw [e1]
    simp_all
  have u10 : PowerEquals P ((e + (f * x))) ((2)⁻¹) (I.root ((e + (f * x))) 2) :=
      ⟨L.root_pow _ _ ru1 u1n, L.pow_half _ u1n⟩
  have nu10 := u10.ne_zero L
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have l1 : ((f * 1)) * ((e + (f * x)))⁻¹ = (((f * 1) * (e)⁻¹)) * ((1 + ((f * x) * (e)⁻¹)))⁻¹ :=
      logDeriv_eq_of_constant_multiple u1n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0 + (((-1) * (2)⁻¹)) * l1
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (e + (f * x)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    generalize (1 + ((f * x) * (e)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    generalize I.root v0b 2 = yv0 at *
    generalize I.root v1b 2 = yv1 at *
    generalize I.root u0b 2 = yv2 at *
    generalize I.root u1b 2 = yv3 at *
    obtain rfl := sq0
    obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.heads rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.heads], fun E _ => rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at h
      exact h)
  have hk1 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "e" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q3
      slope_values [rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at h
      exact h)
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := by first | exact L.ne_zero_of_root_ne_zero (by grind) (by grind) | grind
  have e1 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u1 : (e + (f * x)) ≠ 0 := by first | exact L.ne_zero_of_root_ne_zero (by grind) (by grind) | grind
  refine ⟨?_, ?_⟩
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk0 e0
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u1) hk1 e1

theorem rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.body rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hc'
  simp only [rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "f") * ((env "e"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.heads rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.heads]) rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_01_03Version4_16Rule043OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting]))

/-- The integrand needs `b x > 0`, and the result has a root of `-b x`. -/
theorem rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_no_common_real_domain : rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.NoCommonRealDomain rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, -⟩ := hO
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting])]; simp [rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting])]; simp [rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting]
  simp only [rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hF hR
  simp only [DefinedWithPowers, evalWithPowers, hb, hx, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hR
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hF hR
  have h0 : env "b" * v = 0 := le_antisymm hR.1.2 hR.2.1.2
  simp [h0] at hF

/-- The integrand needs `b x > 0`, and the result has a root of `-b x`. -/
theorem rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting_no_common_real_domain : rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.NoCommonRealDomain rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, -⟩ := hO
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting])]; simp [rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting])]; simp [rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting]
  simp only [rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting] at hF hR
  simp only [DefinedWithPowers, evalWithPowers, hb, hx, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hR
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hF hR
  have h0 : env "b" * v = 0 := le_antisymm hR.1.2 hR.2.1.2
  simp [h0] at hF

end OSR.Rubi
