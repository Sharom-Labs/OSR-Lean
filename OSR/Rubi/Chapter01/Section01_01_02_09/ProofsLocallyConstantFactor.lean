module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.2.9: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul
        (.app2 .mul (.var "d") (.var "f")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨⟨_, j, hj⟩, hm, q, hc⟩ := hc
  subst hm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have e0 : c * e + d * f * x ^ 2 = (c + d * x) * (e + f * x) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * K) u0 v0 e0 (show d * f * (2 * x ^ 1) = d * (e + f * x) +
      (c + d * x) * f by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads], fun E _ => rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  obtain ⟨-, hm, q, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, -⟩ := hx
  subst hm
  exact powDefined_of_eq_product_real h1 h2 (by linear_combination (-x) * q)

theorem rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by slope_values [rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads]) rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting]))

theorem rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined (a + (c * (x) ^ 2)) p := by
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
  have e0 : (a + (c * (x) ^ 2)) = (1) * (((d + (e * x))) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))) :=
      by grind
  have h2 : P.powDefined (d + (e * x)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := (c * (2 * x ^ 1 * 1))) (v' := (e * 1))
      (w' := ((c * 1) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * x))) (m) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((d + (e * x))) (m)) * (P.pow ((f + (g * x))) (n)) * h5

theorem rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads]) rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_09Rule086TwoLinearPowersTimesQuadraticBinomialPowerRewriting]))

theorem rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body F'
      [((.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (e * (g)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : g ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : e ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (d + (e * x)) = (e * (g)⁻¹) * ((f + (g * x))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d + (e * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (d + (e * x)) m := by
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
  have h5 : P.pow ((d + (e * x))) (m) * (P.pow ((f + (g * x))) (m))⁻¹ * P.pow ((f + (g * x))) (m) =
      P.pow ((d + (e * x))) (m) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := (e * 1)) (v' := (g * 1)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  obtain ⟨g0, g0'⟩ := L.alg.add ((f + (g * x))) (m) (n) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination m * l
  · rw [g0']; linear_combination (P.pow ((f + (g * x))) (n)) * (P.pow ((a + (c * (x) ^ 2))) (p)) *
      h5

theorem rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads], fun E _ => rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "m" : ℝ) = j) ∨ 0 < env "e" * (env "g")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact q2.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (d + (e * x)) = (e * (g)⁻¹) * ((f + (g * x))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "g")) (by
      slope_values [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc
      grind)).const_add ((env "f"))).congr fun v => by
      slope_values [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads]) rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting]))

end OSR.Rubi
