module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 3.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting.conditions rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "f") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting.conditions F' rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting.result rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (f : 𝕜) ≠ 0 := by simp_all
  have e0 : (f + (g * (x) ^ 2)) = (f) * ((1 + ((g * (f)⁻¹) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (f + (g * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((f + (g * (x) ^ 2))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((1 + ((g * (f)⁻¹) * (x) ^ 2))) 2 * (I.root ((f + (g * (x) ^ 2))) 2)⁻¹ *
      (I.root ((1 + ((g * (f)⁻¹) * (x) ^ 2))) 2)⁻¹ = (I.root ((f + (g * (x) ^ 2))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (g * (2 * x ^ 1 * 1))) (v' := ((g * (f)⁻¹) * (2 * x ^ 1 * 1))) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination ((a + (b * I.ln ((c * P.pow ((d + (e * x))) (n)))))) * h5

theorem rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting.heads rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting.heads], fun E _ => rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "f" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (f + (g * (x) ^ 2)) = (f) * ((1 + ((g * (f)⁻¹) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (f + (g * (x) ^ 2)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting.conditions rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting.body rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting] at hc'
  simp only [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((env "g") * ((env "f"))⁻¹)) (by
      slope_values [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting.heads rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting.heads]) rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting]))

end OSR.Rubi
