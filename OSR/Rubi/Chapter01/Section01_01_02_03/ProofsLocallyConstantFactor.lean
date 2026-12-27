module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.2.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.conditions rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 4)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.conditions F' rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.result rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : P.powDefined (a + (b * (x) ^ 2)) p := by grind
  have h2 : P.powDefined (c + (d * (x) ^ 2)) p := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 4)) =
      (a + (b * (x) ^ 2)) * (c + (d * (x) ^ 2)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (p + -1 * K) (u' := (b * (2 * x ^ 1 * 1))) (v' := (d * (2 * x ^ 1 * 1)))
    (z' := ((b * d) * (4 * x ^ 3 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.heads rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.heads], fun E _ => rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : (PowerExtension.realWithHeads E).powDefined (a + (b * (x) ^ 2)) p := by grind
  have h2 : (PowerExtension.realWithHeads E).powDefined (c + (d * (x) ^ 2)) p := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 4)) =
      (a + (b * (x) ^ 2)) * (c + (d * (x) ^ 2)) := by grind
  exact powDefined_of_eq_product_real h1 h2 e0

theorem rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.conditions rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.body rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting] at hc'
  simp only [rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by slope_values [rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.heads rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.heads]) rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting]))

theorem rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting.conditions rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting.body F'
      [((.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))), (.var "p"))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting.conditions F' rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting.result rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" =
      q, env "u" = u at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have k0 : (b * (d)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : d ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : b ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (a + (b * P.pow (x) (n))) = (b * (d)⁻¹) * ((c + (d * P.pow (x) (n)))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * P.pow (x) (n))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (b * P.pow (x) (n))) p := by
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
  have h5 : P.pow ((a + (b * P.pow (x) (n)))) (p) * (P.pow ((c + (d * P.pow (x) (n)))) (p))⁻¹ *
      P.pow ((c + (d * P.pow (x) (n)))) (p) = P.pow ((a + (b * P.pow (x) (n)))) (p) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * (n * P.pow x (n + -1)))) (v' := (d * (n * P.pow x (n + -1)))) u0
      v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  obtain ⟨g0, g0'⟩ := L.alg.add ((c + (d * P.pow (x) (n)))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination p * l
  · rw [g0']; linear_combination (u) * (P.pow ((c + (d * P.pow (x) (n)))) (q)) * h5

theorem rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting.heads rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting.heads], fun E _ => rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < env "b" * (env "d")⁻¹ := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact q2.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" =
      q, env "u" = u at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (a + (b * (PowerExtension.realWithHeads E).pow (x) (n))) = (b * (d)⁻¹) *
      ((c + (d * (PowerExtension.realWithHeads E).pow (x) (n)))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have hx : (PowerExtension.realWithHeads E).powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : (PowerExtension.realWithHeads E).pow x (2 * n + -1) = (PowerExtension.realWithHeads E).pow x n *
      (PowerExtension.realWithHeads E).pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting.conditions rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting.body rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := (env "d")) (by
      slope_values [rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting] at hc
      grind)).const_add ((env "c"))).congr fun v => by
      slope_values [rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting.heads rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting.heads]) rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting]))

theorem rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting.heads rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts

theorem rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions F' rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.result rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (x) ^ 2)) = (a) * ((1 + ((b * (a)⁻¹) * (x) ^ 2))) := by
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
  have h5 : I.root ((a + (b * (x) ^ 2))) 2 * (I.root ((1 + ((b * (a)⁻¹) * (x) ^ 2))) 2)⁻¹ * I.root
      ((1 + ((b * (a)⁻¹) * (x) ^ 2))) 2 = I.root ((a + (b * (x) ^ 2))) 2 := by
    rw [mul_assoc, inv_mul_cancel₀ rv0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * (2 * x ^ 1 * 1))) (v' := ((b * (a)⁻¹) * (2 * x ^ 1 * 1))) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination 2⁻¹ * l
  · linear_combination (I.root ((c + (d * (x) ^ 2))) 2)⁻¹ * h5

theorem rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads], fun E _ => rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at h
      exact h)
  have u0 : (env "a" + (env "b" * (x) ^ 2)) ≠ 0 := by
    obtain ⟨q1, q2, q3⟩ := hc
    refine (InterpretationLawsNearPoint.realWithHeads E).base_ne_zero_of_eventually_pow_defined (a := env "a") (b := env "b") 1
      (f := fun x => (env "a" + (env "b" * (x) ^ 2))) (hF.mono fun v hv => ?_)
      (fun y => by ring) (by grind) (by grind)
    slope_values [rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at hv
    exact (by grind)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (a + (b * (x) ^ 2)) = (a) * ((1 + ((b * (a)⁻¹) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at hc'
  simp only [rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((env "b") * ((env "a"))⁻¹)) (by
      slope_values [rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads]) rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting]))

theorem rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting.conditions rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting.conditions F' rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting.result rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (c : 𝕜) ≠ 0 := by simp_all
  have e0 : (c + (d * (x) ^ 2)) = (c) * ((1 + ((d * (c)⁻¹) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * (x) ^ 2))) 2 := by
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
  have h5 : I.root ((1 + ((d * (c)⁻¹) * (x) ^ 2))) 2 * (I.root ((c + (d * (x) ^ 2))) 2)⁻¹ *
      (I.root ((1 + ((d * (c)⁻¹) * (x) ^ 2))) 2)⁻¹ = (I.root ((c + (d * (x) ^ 2))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (d * (2 * x ^ 1 * 1))) (v' := ((d * (c)⁻¹) * (2 * x ^ 1 * 1))) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((a + (b * (x) ^ 2))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * (I.root ((a + (b * (x) ^ 2))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((a + (b * (x) ^ 2))) 2)⁻¹ * h5)

theorem rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting.heads rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting.heads], fun E _ => rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (c + (d * (x) ^ 2)) = (c) * ((1 + ((d * (c)⁻¹) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * (x) ^ 2)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting.conditions rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting.body rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting] at hc'
  simp only [rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((env "d") * ((env "c"))⁻¹)) (by
      slope_values [rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting.heads rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting.heads]) rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting]))

theorem rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting.conditions rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "p"))),
        ((.var "x"), (.app2 .mul (.var "n") (.var "q")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting.conditions F' rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting.result rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "d" = d, env "n" = n, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  generalize I.ext.fn "k1" [q] = K2 at *
  obtain ⟨⟨_, j1, hj1⟩, ⟨_, j2, hj2⟩⟩ := hc
  subst hj1
  subst hj2
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((n * p)) (P.pow x ((n * p))) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (((a1.add L a2).add L ((a0.zpow L j1).zpow L (-1))).add L
      ((a0.zpow L j2).zpow L (-1))).congr (b := (n * ((p + ((-1) * ((j1 : ℤ) : 𝕜))) +
      (q + ((-1) * ((j2 : ℤ) : 𝕜)))))) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := (a1.add L a2).congr (b := (n * (p + q))) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  have e0 : (b * P.pow (x) (n)) = (b) * P.pow x (n) := by
    try simp only [w2, w3, w4]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * p)) = y1 at *
    all_goals try generalize P.pow x ((n * q)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((b * P.pow (x) (n))) (p) (P.pow ((b * P.pow (x) (n))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d5 := u00.1
  obtain ⟨d6, w6⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : (d * P.pow (x) (n)) = (d) * P.pow x (n) := by
    try simp only [w2, w3, w4]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * p)) = y1 at *
    all_goals try generalize P.pow x ((n * q)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P ((d * P.pow (x) (n))) (q) (P.pow ((d * P.pow (x) (n))) (q)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d7 := u10.1
  obtain ⟨d8, w8⟩ := (u10.add L ((PowerEquals.int L u1n j2).zpow L (-1))).congr
      (b := (q + ((-1) * ((j2 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have c81 := L.pow.int_defined (b) j1 (by simp_all)
  have c82 := L.pow.int_defined (d) j2 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (b * P.pow (x) (n)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w6 ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (d * P.pow (x) (n)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    have z12 := congrArg (· ^ j2) f1
    simp only [mul_zpow] at z12
    simp only [← hu1] at nu10 u1n w8 ⊢
    try simp only [w2, w3, w4, w6, w8, L.pow.pow_int, zpow_neg_one]
    simp only [z01, z12, w2, w3, w4, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * p)) = y1 at *
    try generalize P.pow x ((n * q)) = y2 at *
    try generalize P.pow u0b (p) = yv0 at *
    try generalize P.pow u1b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting.conditions rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting.body rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting] at hc'
  simp only [rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting.heads rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting.heads]) rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting]))

theorem rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.conditions rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.body F'
      [((.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul
        (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))
        (.pow (.var "x") (.int 4)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.conditions F' rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.result rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨k0, j, hj⟩, q2, q3, q4, q5, q6, q7⟩ := hc
  subst hj
  obtain ⟨hR, hS⟩ := hF
  obtain ⟨hW, hT⟩ := hz
  have hT2 : P.pow (-1 * a * c + -1 * b * d * x ^ 4) p =
      P.pow (a + b * x ^ 2) p * P.pow (-1 * c + -1 * d * x ^ 2) p := by
    have e1 : -1 * a * c + -1 * b * d * x ^ 4 =
        (a + b * x ^ 2) * (-1 * c + -1 * d * x ^ 2) := by
      linear_combination x ^ 2 * q2
    have hi : (∃ n : ℤ, p = n) → P.pow (-1 * a * c + -1 * b * d * x ^ 4) p =
        P.pow (a + b * x ^ 2) p * P.pow (-1 * c + -1 * d * x ^ 2) p := by
      rintro ⟨n, rfl⟩
      rw [e1, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, mul_zpow]
    rcases q3 with h | ha
    · exact hi h
    rcases q4 with h | ⟨-, hk⟩
    · exact hi h
    have e2 : a + -(b * x ^ 2) = (-1 * c * a⁻¹)⁻¹ * (-1 * c + -1 * d * x ^ 2) := by
      have c0 : c ≠ 0 := by
        rintro rfl
        exact mul_ne_zero q5 q7 (by linear_combination q2)
      field_simp
      linear_combination -x ^ 2 * q2
    have e3 : -1 * c + -1 * d * x ^ 2 = -1 * c * a⁻¹ * (a + -(b * x ^ 2)) := by
      field_simp
      linear_combination -x ^ 2 * q2
    have hE : P.powDefined (a + -(b * x ^ 2)) p := e2 ▸ J.mul_pos _ _ _ (J.pos_inv _ hk) hW
    obtain ⟨-, m1⟩ := L.take_constant (.inr hk) e3 hW hE
    obtain ⟨-, m2⟩ := L.take_conjugates J (z := b * x ^ 2) (.inr ha) rfl (sub_eq_add_neg _ _).symm
      (.inr hk) (e1.trans (by rw [e3]; ring)) hT hR hE
    rw [m2, m1]
    ring
  have s0 := L.pow.ne_zero _ _ hS
  have w0 := L.pow.ne_zero _ _ hW
  have ew : -1 * c + -1 * d * x ^ 2 = -(c + d * x ^ 2) := by ring
  obtain ⟨m3, m4⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hS hS (by push_cast; ring)
  obtain ⟨m5, m6⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hW hW (by push_cast; ring)
  have m7 := L.pow.int_defined (-1) j (by norm_num)
  refine ⟨hT, by grind, ?_, ?_⟩
  · rw [ew]
    field_simp
    ring
  · have n1 := L.pow_ne hW
    have n2 : (-1 : 𝕜) ^ j ≠ 0 := zpow_ne_zero _ (by norm_num)
    have n3 := zpow_ne_zero j s0
    rw [hT2, m4, m6, L.pow.pow_int]
    have e4 : (-1 * c + -1 * d * x ^ 2) ^ (-j) = ((-1) ^ j * (c + d * x ^ 2) ^ j)⁻¹ := by
      rw [ew, neg_eq_neg_one_mul, mul_zpow, zpow_neg, zpow_neg, mul_inv]
    simp only [e4, zpow_neg, zpow_zero, zpow_one, mul_one]
    clear e4 hT2 m6
    generalize P.pow (-1 * c + -1 * d * x ^ 2) p = w at *
    field_simp

theorem rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.conditions rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.body rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting] at hc'
  simp only [rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((-1) * (env "d"))) (by grind)).const_add
        (((-1) * (env "c")))).congr fun v => by
      slope_values [rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_fourth_power t).const_mul (c := (((-1) * (env "b")) * (env "d"))) (by grind)).const_add
        ((((-1) * (env "a")) * (env "c")))).congr fun v => by
      slope_values [rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.heads rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.heads]) rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting]))

theorem rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions F' rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.result rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  obtain ⟨h1, h2⟩ := hz
  have ew : 1 + -1 * b * x ^ 2 * a⁻¹ = 1 - b * x ^ 2 * a⁻¹ := by ring
  have ep : 1 + -1 * b ^ 2 * x ^ 4 * (a ^ 2)⁻¹ =
      (1 + b * x ^ 2 * a⁻¹) * (1 - b * x ^ 2 * a⁻¹) := by
    field_simp
    ring
  have et : a + b * x ^ 2 = a * (1 + b * x ^ 2 * a⁻¹) := by
    field_simp
  have es : c + d * x ^ 2 = c * (1 - b * x ^ 2 * a⁻¹) := by
    field_simp
    linear_combination x ^ 2 * q1
  rw [ew] at h2 ⊢
  rw [ep]
  obtain ⟨h3, m2⟩ := J.conj 1 (b * x ^ 2 * a⁻¹) 2⁻¹ J.one h1 h2
  have p0 := L.pow.ne_zero _ _ h1
  have p1 := L.pow.ne_zero _ _ h2
  have r1 := L.root_of_half _ _ 1 h1 (by norm_num)
  have r2 := L.root_of_half _ _ 1 h2 (by norm_num)
  have r3 := L.root_of_half _ _ 1 h3 (by norm_num)
  rw [L.pow_half _ p0, L.pow_half _ p1, L.pow_half _ (mul_ne_zero p0 p1)] at m2
  have t0 : a + b * x ^ 2 ≠ 0 := et ▸ mul_ne_zero (by grind) p0
  have s0 : c + d * x ^ 2 ≠ 0 := es ▸ mul_ne_zero (by grind) p1
  have r4 : I.rootDefined (a + b * x ^ 2) 2 := by grind
  have r5 : I.rootDefined (c + d * x ^ 2) 2 := by grind
  have n1 := L.root_ne_zero r1 p0
  have n2 := L.root_ne_zero r2 p1
  have n4 := L.root_ne_zero r4 t0
  have n5 := L.root_ne_zero r5 s0
  have q0 := mul_ne_zero p0 p1
  refine ⟨by grind, ⟨⟨q4, ⟨pow_ne_zero 2 q4, q0⟩, r3⟩, ⟨t0, r4⟩, s0, r5⟩, ?_, ?_⟩
  · have d0 : d = -(b * c) * a⁻¹ := by
      field_simp
      linear_combination q1
    have g : a - b * x ^ 2 ≠ 0 := by
      intro h
      refine p1 ?_
      field_simp
      linear_combination h
    rw [es, d0]
    have p2 : 1 - b * x ^ 2 * a⁻¹ = (a - b * x ^ 2) * a⁻¹ := by field_simp
    have p3 : 1 + b * x ^ 2 * a⁻¹ = (a + b * x ^ 2) * a⁻¹ := by field_simp
    rw [p2, p3]
    field_simp
    ring
  · have s1 := L.root_sq _ r1
    have s4 := L.root_sq _ r4
    rw [m2]
    nth_rw 2 [et] at s4
    generalize I.root (1 + b * x ^ 2 * a⁻¹) 2 = y1 at *
    generalize I.root (1 - b * x ^ 2 * a⁻¹) 2 = y2 at *
    generalize I.root (a + b * x ^ 2) 2 = y3 at *
    generalize I.root (c + d * x ^ 2) 2 = y4 at *
    rw [← s1] at s4
    clear s1 m2
    field_simp
    linear_combination -s4

theorem rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads], fun E _ => rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
      (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at hc hx ⊢
  have x0 : 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    have h := exprValue_pos_of_ln_defined_real q2
    slope_values [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at h
    exact h
  have x1 : 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    have h := exprValue_pos_of_ln_defined_real q3
    slope_values [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at h
    exact h
  have t1 : env "a" + env "b" * x ^ 2 ≠ 0 := by
    intro h
    have m : IsLocalMin (fun v => env "a" + env "b" * v ^ 2) x := hF.mono fun v hv => by
      slope_values [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at hv
      have k := L.root_sq _ hv.1
      change env "a" + env "b" * x ^ 2 ≤ env "a" + env "b" * v ^ 2
      rw [h, ← k]
      exact sq_nonneg _
    have k := m.hasDerivAt_eq_zero (((hasDerivAt_pow 2 x).const_mul _).const_add _)
    have b0 : env "b" ≠ 0 := by grind
    have hx0 : x = 0 := by simpa [b0] using k
    rw [hx0] at h
    simp at h
    exact x0.ne' h
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have r1 : (FieldInterpretation.real.withHeadInterpretation E).rootDefined (a + b * x ^ 2) 2 := by grind
  have r2 : (FieldInterpretation.real.withHeadInterpretation E).rootDefined (c + d * x ^ 2) 2 := by grind
  have t2 : 0 ≤ a + b * x ^ 2 := L.root_sq _ r1 ▸ sq_nonneg _
  have s2 : 0 ≤ c + d * x ^ 2 := L.root_sq _ r2 ▸ sq_nonneg _
  have s1 : c + d * x ^ 2 ≠ 0 := by
    intro h
    have k := (L.root_sq _ r2).trans h
    exact (show _ ≠ (0 : ℝ) from hx.2.2) (pow_eq_zero_iff two_ne_zero |>.1 k)
  have e1 : a + b * x ^ 2 = a * (1 + b * x ^ 2 * a⁻¹) := by
    field_simp
  have e2 : c + d * x ^ 2 = c * (1 + -1 * b * x ^ 2 * a⁻¹) := by
    field_simp
    linear_combination x ^ 2 * q1
  exact ⟨.inl ((mul_pos_iff_of_pos_left x0).1 (e1 ▸ lt_of_le_of_ne t2 t1.symm)),
    .inl ((mul_pos_iff_of_pos_left x1).1 (e2 ▸ lt_of_le_of_ne s2 s1.symm))⟩

theorem rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at hc'
  simp only [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "b") * ((env "a"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((-1) * (env "b")) * ((env "a"))⁻¹) (by grind)).const_add
        (1)).congr fun v => by
      slope_values [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads]) rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting]))

end OSR.Rubi
