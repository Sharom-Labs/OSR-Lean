module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.1.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
        (.app2 .mul (.var "c") (.var "e")) (.pow (.var "x") (.int 3)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q, q2, ⟨i, hi⟩, hc⟩ := hc
  obtain ⟨h1', h2⟩ := hF
  have u0' := L.pow.ne_zero _ _ h1'
  have h1 : P.powDefined (d + e * x) p := by
    have := L.pow.shift_defined _ _ (1 - i) h1'
    rwa [show m + ((1 - i : ℤ) : 𝕜) = p by push_cast; linear_combination hi] at this
  have h6 := L.pow.pow_add_int (d + e * x) p (i - 1) u0'
  rw [show p + ((i - 1 : ℤ) : 𝕜) = m by push_cast; linear_combination -hi] at h6
  have h7 : P.powDefined (d + e * x) (m + -1 * p) ∧ P.pow (d + e * x) (m + -1 * p) =
      (d + e * x) ^ (i - 1) := by
    rw [show m + -1 * p = ((i - 1 : ℤ) : 𝕜) by push_cast; linear_combination hi]
    exact ⟨L.pow.int_defined _ _ u0', L.pow.pow_int _ _⟩
  have e0 : a * d + c * e * x ^ 3 = (d + e * x) * (a + b * x + c * x ^ 2) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (p + -1 * K) u0 v0 e0 (show c * e * (3 * x ^ 2) = e *
      (a + b * x + c * x ^ 2) + (d + e * x) * (b + c * (2 * x ^ 1)) by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  obtain ⟨-, q, q2, ⟨i, hi⟩, -⟩ := hc
  have h1 := L.pow.shift_defined _ _ (1 - i) hx.1
  rw [show m + ((1 - i : ℤ) : ℝ) = p by push_cast; linear_combination hi] at h1
  exact powDefined_of_eq_product_real h1 hx.2 (by linear_combination (-x) * q - x ^ 2 * q2)

theorem rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by slope_values [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.heads]) rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.conditions rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.body F'
      [((.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a"))
        (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.var "c")) (.var "x")) (.pow (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int (-1))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.conditions F' rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.result rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : (((4 * a * c) + ((-1) * b ^ 2)) * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((4 * a * c) + ((-1) * b ^ 2)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have kp : (((b) ^ 2 + ((((-1) * 4) * a) * c))) ≠ 0 := fun h => kn (by linear_combination -h)
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (((4 * a * c) + ((-1) * b ^ 2)) * (c)⁻¹) *
      (((((((-1) * a) * c) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) +
      (((((-1) * b) * c) * x) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) +
      ((((-1) * (c) ^ 2) * (x) ^ 2) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * c) * ((a + (b * x)) + (c * (x) ^ 2))) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) = ((((((-1) * a) * c) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) + (((((-1) * b) * c) * x) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) + ((((-1) * (c) ^ 2) * (x) ^ 2) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((a + (b * x)) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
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
  have h5 : P.pow (((a + (b * x)) + (c * (x) ^ 2))) (p) *
      (P.pow (((((((-1) * a) * c) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) +
      (((((-1) * b) * c) * x) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) +
      ((((-1) * (c) ^ 2) * (x) ^ 2) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹))) (p))⁻¹ * P.pow
      (((((((-1) * a) * c) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) +
      (((((-1) * b) * c) * x) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) +
      ((((-1) * (c) ^ 2) * (x) ^ 2) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹))) (p) = P.pow
      (((a + (b * x)) + (c * (x) ^ 2))) (p) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((((-1) * c) * ((b * 1) + (c * (2 * x ^ 1 * 1)))) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((b) ^ 2 + ((((-1) * 4) * a) * c)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination p * l
  · linear_combination ((d + (e * x)))⁻¹ * h5

theorem rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.heads rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.heads], fun E _ => rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < ((4 * env "a" * env "c") + ((-1) * env "b" ^ 2)) *
      (env "c")⁻¹ := by
    obtain ⟨q1, q2⟩ := hc
    exact q1.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have k0 : ((4 * a * c) + ((-1) * b ^ 2)) * (c)⁻¹ ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((4 * a * c) + ((-1) * b ^ 2)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have kp : (((b) ^ 2 + ((((-1) * 4) * a) * c))) ≠ 0 := fun h => kn (by linear_combination -h)
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (((4 * a * c) + ((-1) * b ^ 2)) * (c)⁻¹) *
      (((((((-1) * a) * c) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) +
      (((((-1) * b) * c) * x) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) +
      ((((-1) * (c) ^ 2) * (x) ^ 2) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹))) := by
    rw [show ((4 * a * c) + ((-1) * b ^ 2)) = -(((b) ^ 2 + ((((-1) * 4) * a) * c))) by ring]
    generalize hD : ((b) ^ 2 + ((((-1) * 4) * a) * c)) = D at *
    field_simp
    ring
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.conditions rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.body rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting] at hc'
  simp only [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting] at hv ⊢
      grind,
      (hasNonzeroDerivativeNear_trinomial (((-1) * (env "a") * (env "c")) *
        ((env "b") ^ 2 + (-1) * 4 * (env "a") * (env "c"))⁻¹)
        (b := ((-1) * (env "b") * (env "c")) * ((env "b") ^ 2 + (-1) * 4 * (env "a") * (env "c"))⁻¹)
        (c := ((-1) * (env "c") ^ 2) * ((env "b") ^ 2 + (-1) * 4 * (env "a") * (env "c"))⁻¹) (by
      slope_values [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting] at hc
      grind) t).congr fun v => by
      slope_values [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.heads rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.heads]) rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting]))

theorem rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.conditions rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "b")
        (.app2 .mul (.var "c") (.var "x"))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.conditions F' rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.result rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨q1, q2⟩ := hc
  have dx0 : P.powDefined x (2)⁻¹ := by grind
  have x0 := L.pow.ne_zero _ _ dx0
  have rx := L.root_of_half _ _ 1 dx0 (by norm_num)
  have a0 : PowerEquals P x (2)⁻¹ (I.root x 2) := ⟨dx0, L.pow_half _ x0⟩
  have na0 := a0.ne_zero L
  have dv00 : P.powDefined ((b + (c * x))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P ((b + (c * x))) ((2)⁻¹) (I.root ((b + (c * x))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have e0 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    all_goals try generalize I.root x 2 = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined (((b * x) + (c * (x) ^ 2))) 2 := by grind
  have u0n : ((b * x) + (c * (x) ^ 2)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P (((b * x) + (c * (x) ^ 2))) ((2)⁻¹) (I.root (((b * x) + (c * (x) ^ 2))) 2)
      := ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try generalize I.root x 2 = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · have sq0 := L.root_sq _ rv00
    obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (b + (c * x)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root x 2 = y0 at *
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root u0b 2 = yv1 at *
    try obtain rfl := sq0
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.conditions rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.body rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hc'
  simp only [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.heads rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.heads]) rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting]))

end OSR.Rubi
