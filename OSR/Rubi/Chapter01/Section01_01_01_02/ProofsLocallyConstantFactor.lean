module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.VariesQuadratic

@[expose] public section

/-!
# Rubi section 1.1.1.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_02Rule012TwoLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_02Rule012TwoLinearPowersRewriting.conditions rubi01_01_01_02Rule012TwoLinearPowersRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule012TwoLinearPowersRewriting.conditions F' rubi01_01_01_02Rule012TwoLinearPowersRewriting.result rubi01_01_01_02Rule012TwoLinearPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_02Rule012TwoLinearPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : P.powDefined (a + (b * x)) m := by grind
  have h2 : P.powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * K) (u' := (b * 1)) (v' := (d * 1))
    (z' := ((b * d) * (2 * x ^ 1 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_01_01_02Rule012TwoLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule012TwoLinearPowersRewriting.heads rubi01_01_01_02Rule012TwoLinearPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule012TwoLinearPowersRewriting.heads], fun E _ => rubi01_01_01_02Rule012TwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_02Rule012TwoLinearPowersRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : (PowerExtension.realWithHeads E).powDefined (a + (b * x)) m := by grind
  have h2 : (PowerExtension.realWithHeads E).powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  exact powDefined_of_eq_product_real h1 h2 e0

theorem rubi01_01_01_02Rule012TwoLinearPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_02Rule012TwoLinearPowersRewriting.conditions rubi01_01_01_02Rule012TwoLinearPowersRewriting.body rubi01_01_01_02Rule012TwoLinearPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_02Rule012TwoLinearPowersRewriting] at hc'
  simp only [rubi01_01_01_02Rule012TwoLinearPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by slope_values [rubi01_01_01_02Rule012TwoLinearPowersRewriting])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_02Rule012TwoLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule012TwoLinearPowersRewriting.heads rubi01_01_01_02Rule012TwoLinearPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule012TwoLinearPowersRewriting.heads]) rubi01_01_01_02Rule012TwoLinearPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_02Rule012TwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_02Rule012TwoLinearPowersRewriting]))

theorem rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting.conditions rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting.body F'
      [((.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting.conditions F' rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting.result rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "u" =
      u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (b * (d)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : d ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : b ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (a + (b * x)) = (b * (d)⁻¹) * ((c + (d * x))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (b * x)) m := by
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
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((a + (b * x))) (m) * (P.pow ((c + (d * x))) (m))⁻¹ * P.pow ((c + (d * x))) (m) =
      P.pow ((a + (b * x))) (m) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * 1)) (v' := (d * 1)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  obtain ⟨g0, g0'⟩ := L.alg.add ((c + (d * x))) (m) (n) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination m * l
  · rw [g0']; linear_combination (u) * (P.pow ((c + (d * x))) (n)) * h5

theorem rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting.heads rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting.heads], fun E _ => rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "m" : ℝ) = j) ∨ 0 < env "b" * (env "d")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact q2.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "u" =
      u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (a + (b * x)) = (b * (d)⁻¹) * ((c + (d * x))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting.conditions rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting.body rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting] at hc'
  simp only [rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "d")) (by
      slope_values [rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting] at hc
      grind)).const_add ((env "c"))).congr fun v => by
      slope_values [rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting.heads rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting.heads]) rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting]))

theorem rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting.heads rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting_holds_off_all_cuts

theorem rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting.conditions rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting.body F'
      [((.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c"))
        (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.var "a") (.var "d"))) (.var "x")))
        (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting.conditions F' rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting.result rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨q1, q2⟩ := hc
  have hU : P.powDefined (a + b * x) m := by grind
  have hW : P.powDefined (c + d * x) m := by grind
  have hV : P.powDefined (a * c + (b * c + a * d) * x + b * d * x ^ 2) m := hz
  have ev : a * c + (b * c + a * d) * x + b * d * x ^ 2 = 1 * (a + b * x) * (c + d * x) := by
    linear_combination 0
  have u0 := L.pow.ne_zero _ _ hU
  have w0 := L.pow.ne_zero _ _ hW
  have v0 := L.pow.ne_zero _ _ hV
  have n1 := L.pow_ne hV
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have s := logDeriv_of_eq_const_mul_product (u' := b * c + a * d + b * d * (2 * x ^ 1)) (v' := b) (w' := d) v0 u0
      w0 ev (by
      linear_combination 0)
    linear_combination -m * s
  · generalize P.pow (a * c + (b * c + a * d) * x + b * d * x ^ 2) m = y1 at *
    field_simp

theorem rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting.heads rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting.heads], fun E _ => rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨q1, q2⟩ := hc
  have ev : a * c + (b * c + a * d) * x + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by
    linear_combination 0
  rw [ev]
  exact powDefined_mul_real (E := E) (show (PowerExtension.realWithHeads E).powDefined (a + b * x) m by grind)
    (show (PowerExtension.realWithHeads E).powDefined (c + d * x) m by grind)

theorem rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting.conditions rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting.body rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting] at hc'
  simp only [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_quadratic (b := (env "b") * (env "c") + (env "a") * (env "d"))
        (c := (env "b") * (env "d")) (.var t) (.of_forall fun v => differentiableAt_id)
        (by grind)).const_add ((env "a") * (env "c"))).congr fun v => by
      slope_values [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting.heads rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting.heads]) rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting]))

theorem rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.conditions rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.body F'
      [((.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c"))
        (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.var "a") (.var "d"))) (.var "x")))
        (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.conditions F' rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.result rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨q1, q2⟩ := hc
  have hU : P.powDefined (a + b * x) m := by grind
  have hW : P.powDefined (c + d * x) m := by grind
  have hV : P.powDefined (a * c + (b * c + a * d) * x + b * d * x ^ 2) m := hz
  have ev : a * c + (b * c + a * d) * x + b * d * x ^ 2 = 1 * (a + b * x) * (c + d * x) := by
    linear_combination 0
  have u0 := L.pow.ne_zero _ _ hU
  have w0 := L.pow.ne_zero _ _ hW
  have v0 := L.pow.ne_zero _ _ hV
  have n1 := L.pow_ne hV
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring
  · rw [← one_mul (a + b * x), ← ev]
    simp only [one_mul]
    generalize P.pow (a * c + (b * c + a * d) * x + b * d * x ^ 2) m = y1 at *
    field_simp

theorem rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.heads rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.heads], fun E _ => rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨q1, q2⟩ := hc
  have ev : a * c + (b * c + a * d) * x + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by
    linear_combination 0
  rw [ev]
  exact powDefined_mul_real (E := E) (show (PowerExtension.realWithHeads E).powDefined (a + b * x) m by grind)
    (show (PowerExtension.realWithHeads E).powDefined (c + d * x) m by grind)

theorem rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.conditions rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.body rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting] at hc'
  simp only [rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_quadratic (b := (env "b") * (env "c") + (env "a") * (env "d"))
        (c := (env "b") * (env "d")) (.var t) (.of_forall fun v => differentiableAt_id)
        (by grind)).const_add ((env "a") * (env "c"))).congr fun v => by
      slope_values [rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.heads rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.heads]) rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting]))

end OSR.Rubi
