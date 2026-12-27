module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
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
theorem rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.heads rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.heads]) rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting]))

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
theorem rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.heads rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting.heads]) rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting_branch_cuts_thin_complex (.inl rfl)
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
theorem rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.heads rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting.heads]) rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting]))

end OSR.Rubi
