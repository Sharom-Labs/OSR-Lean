module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedHalfAnglePowers
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Rubi.Chapter04.Section04_07_07.ProofsHalfAngles
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.7.7: powers of f + g sin(d + e x) and f + g cos(d + e x) as powers of a half angle -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem Section04_07_07.linear_sin_eq_half_angle_cos_sq {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hneg : ∀ u, I.cos (-u) = I.cos u ∧ I.sin (-u) = -I.sin u)
    (hk : ∃ k : 𝕜, 2 * k ^ 2 = 1 ∧ I.cos (I.pi * 4⁻¹) = k ∧ I.sin (I.pi * 4⁻¹) = k) {f g : 𝕜} (d e x : 𝕜)
    (h1 : f ^ 2 + -1 * g ^ 2 = 0) (g0 : g ≠ 0) :
    f + g * I.sin (d + e * x) = 2 * f * I.cos (d * 2⁻¹ + -1 * f * I.pi * (4 * g)⁻¹ + e * x * 2⁻¹) ^ 2 ∧
      g * I.cos (d + e * x) = -(2 * f * I.sin (d * 2⁻¹ + -1 * f * I.pi * (4 * g)⁻¹ + e * x * 2⁻¹) *
        I.cos (d * 2⁻¹ + -1 * f * I.pi * (4 * g)⁻¹ + e * x * 2⁻¹)) := by
  obtain ⟨k, k1, k2, k3⟩ := hk
  have q := L.fn.sq ((d + e * x) * 2⁻¹)
  have s2 := L.fn.sin_two ((d + e * x) * 2⁻¹)
  have c2 := L.fn.cos_add ((d + e * x) * 2⁻¹) ((d + e * x) * 2⁻¹)
  rw [show 2 * ((d + e * x) * 2⁻¹) = d + e * x by ring] at s2
  rw [show (d + e * x) * 2⁻¹ + (d + e * x) * 2⁻¹ = d + e * x by ring] at c2
  have f0 : f ≠ 0 := by
    rintro rfl
    exact g0 (pow_eq_zero_iff (two_ne_zero)|>.1 (by linear_combination -h1))
  rcases mul_eq_zero.1 (show (f - g) * (f + g) = 0 by linear_combination h1) with h | h
  · obtain rfl : f = g := by linear_combination h
    rw [show d * 2⁻¹ + -1 * f * I.pi * (4 * f)⁻¹ + e * x * 2⁻¹ = (d + e * x) * 2⁻¹ + -(I.pi * 4⁻¹) by field_simp; ring,
      s2, c2, L.fn.cos_add, L.fn.sin_add, (hneg _).1, (hneg _).2, k2, k3]
    generalize I.sin ((d + e * x) * 2⁻¹) = S at *
    generalize I.cos ((d + e * x) * 2⁻¹) = C at *
    exact ⟨by linear_combination -f * (S + C) ^ 2 * k1 - f * q, by linear_combination f * (S ^ 2 - C ^ 2) * k1⟩
  · obtain rfl : f = -g := by linear_combination h
    rw [show d * 2⁻¹ + -1 * -g * I.pi * (4 * g)⁻¹ + e * x * 2⁻¹ = (d + e * x) * 2⁻¹ + I.pi * 4⁻¹ by field_simp; ring,
      s2, c2, L.fn.cos_add, L.fn.sin_add, k2, k3]
    generalize I.sin ((d + e * x) * 2⁻¹) = S at *
    generalize I.cos ((d + e * x) * 2⁻¹) = C at *
    exact ⟨by linear_combination g * (C - S) ^ 2 * k1 + g * q, by linear_combination -g * (C ^ 2 - S ^ 2) * k1⟩

theorem Section04_07_07.cos_and_sin_eq_half_angle {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (d e x : 𝕜) :
    I.cos (d + e * x) = 2 * I.cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 - 1 ∧
      I.cos (d + e * x) = 1 - 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 ∧
      I.sin (d + e * x) = 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) * I.cos (d * 2⁻¹ + e * x * 2⁻¹) := by
  have q := L.fn.sq (d * 2⁻¹ + e * x * 2⁻¹)
  have s2 := L.fn.sin_two (d * 2⁻¹ + e * x * 2⁻¹)
  have c2 := L.fn.cos_add (d * 2⁻¹ + e * x * 2⁻¹) (d * 2⁻¹ + e * x * 2⁻¹)
  rw [show 2 * (d * 2⁻¹ + e * x * 2⁻¹) = d + e * x by ring] at s2
  rw [show d * 2⁻¹ + e * x * 2⁻¹ + (d * 2⁻¹ + e * x * 2⁻¹) = d + e * x by ring] at c2
  exact ⟨by linear_combination c2 - q, by linear_combination c2 + q, by linear_combination s2⟩

theorem rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingRealForm.heads rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingRealForm] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff]
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  refine ⟨(2 * f) ^ n, .of_forall fun x hF => ?_⟩
  obtain ⟨hF1, hB⟩ := hF
  obtain ⟨h1, g0⟩ := hc
  obtain ⟨key, key'⟩ := Section04_07_07.linear_sin_eq_half_angle_cos_sq L Section04_07_07.real_trig_parity_and_quarter_pi_values.1 Section04_07_07.real_trig_parity_and_quarter_pi_values.2 d e x h1 g0
  rw [key] at hB ⊢
  obtain ⟨w0, hp⟩ := mul_sq_rpow_eq_mul_abs_rpow hB
  have hW := (Real.rpow_pos_of_pos (abs_pos.2 w0) (2 * n)).ne'
  have hd := abs_pos.2 w0
  have Q0 : ¬4 * g = 0 := mul_ne_zero (by norm_num) g0
  rw [hp]
  refine ⟨by first | exact ⟨hF1, .inl hd⟩ | exact ⟨hF1, Q0, .inl hd⟩, by first | exact ⟨hB, .inl hd, hW⟩ | exact ⟨hB, ⟨Q0, .inl hd⟩, hW⟩ | exact ⟨hB, Q0, .inl hd⟩ | exact ⟨hB, ⟨hW, .inl hd⟩⟩ | exact ⟨hB, ⟨Q0, hW⟩, Q0, .inl hd⟩ | exact ⟨hB, hW, Q0, .inl hd⟩ | tauto, ?_, ?_⟩
  · exact mul_inv_cancel_right₀ hW _
  · ring

theorem rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts_holds_complex_with_heads_aux {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts.conditions rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts.body F'
      [((.app1 .cos (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.const .pi)) (.pow (.app2 .mul (.int 4) (.var "g")) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))), (.app2 .mul (.int 2) (.var "n")))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts.conditions F' rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts.result rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hF1, hB'⟩ := hF
  obtain ⟨h1, g0, e0⟩ := hc
  obtain ⟨key, key'⟩ := Section04_07_07.linear_sin_eq_half_angle_cos_sq L Section04_07_07.complex_trig_parity_and_quarter_pi_values.1 Section04_07_07.complex_trig_parity_and_quarter_pi_values.2 d e x h1 g0
  have y0 := L.pow.ne_zero _ _ hB'
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.alg.ne_zero _ _ hz
  have f0 : f ≠ 0 := by
    intro h
    rw [key, h] at y0
    exact y0 (by ring)
  have cn : ∀ X Y Z : ℂ, Y ≠ 0 → X * Y⁻¹ * (Z * Y) = X * Z := fun X Y Z h => by field_simp
  have q0 : ¬4 * g = 0 := mul_ne_zero (by norm_num) g0
  constructorm* _ ∧ _
  all_goals first | exact hF1 | exact q0 | exact hz | exact hB' | exact y0 | exact w0 | exact (cn _ _ _ W0).trans (mul_comm _ _) | skip
  rw [key, show g * ((FieldInterpretation.complex.withHeadInterpretation E).cos (d + e * x) * e) = g * (FieldInterpretation.complex.withHeadInterpretation E).cos (d + e * x) * e by ring, key']
  field_simp
  try ring

theorem rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts.conditions rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts.body rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have e0 := ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts])
  have g0 := ne_zero_of_conditionHoldsWithPowers hcs "g" (by simp [rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts])
  exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers, g0],
    (hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := env "d" * 2⁻¹ + -1 * env "f" * (FieldInterpretation.complex.withHeadInterpretation E).pi * (4 * env "g")⁻¹)
      (b := env "e" * 2⁻¹) (mul_ne_zero e0 (inv_ne_zero two_ne_zero))).congr fun v => by
        slope_values [evalWithPowers]
        simp only [(InterpretationLaws.complexWithHeads E).pow.pow_neg_one]
        congr 1
        ring⟩

theorem rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts.heads rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts.heads]) rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts_holds_complex_with_heads_aux E (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts]))

theorem rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingRealForm.heads rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingRealForm] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff]
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  refine ⟨(2 * f) ^ n, .of_forall fun x hF => ?_⟩
  obtain ⟨hF1, hB⟩ := hF
  obtain ⟨c1, c2, s2⟩ := Section04_07_07.cos_and_sin_eq_half_angle L d e x
  have key : f + g * (FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x) = 2 * f * (FieldInterpretation.real.withHeadInterpretation E).cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by rw [c1]; linear_combination (1 - 2 * (FieldInterpretation.real.withHeadInterpretation E).cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * hc
  rw [key] at hB ⊢
  obtain ⟨w0, hp⟩ := mul_sq_rpow_eq_mul_abs_rpow hB
  have hW := (Real.rpow_pos_of_pos (abs_pos.2 w0) (2 * n)).ne'
  have hd := abs_pos.2 w0
  skip
  rw [hp]
  refine ⟨by first | exact ⟨hF1, .inl hd⟩ | exact ⟨hF1, Q0, .inl hd⟩, by first | exact ⟨hB, .inl hd, hW⟩ | exact ⟨hB, ⟨Q0, .inl hd⟩, hW⟩ | exact ⟨hB, Q0, .inl hd⟩ | exact ⟨hB, ⟨hW, .inl hd⟩⟩ | exact ⟨hB, ⟨Q0, hW⟩, Q0, .inl hd⟩ | exact ⟨hB, hW, Q0, .inl hd⟩ | tauto, ?_, ?_⟩
  · exact mul_inv_cancel_right₀ hW _
  · ring

theorem rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts_holds_complex_with_heads_aux {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.conditions rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.body F'
      [((.app1 .cos (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))), (.app2 .mul (.int 2) (.var "n")))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.conditions F' rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.result rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hF1, hB'⟩ := hF
  obtain ⟨c1, c2, s2⟩ := Section04_07_07.cos_and_sin_eq_half_angle L d e x
  obtain ⟨h1, e0⟩ := hc
  have key : f + g * (FieldInterpretation.complex.withHeadInterpretation E).cos (d + e * x) = 2 * f * (FieldInterpretation.complex.withHeadInterpretation E).cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by rw [c1]; linear_combination (1 - 2 * (FieldInterpretation.complex.withHeadInterpretation E).cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * h1
  have y0 := L.pow.ne_zero _ _ hB'
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.alg.ne_zero _ _ hz
  have f0 : f ≠ 0 := by
    intro h
    rw [key, h] at y0
    exact y0 (by ring)
  have cn : ∀ X Y Z : ℂ, Y ≠ 0 → X * Y⁻¹ * (Z * Y) = X * Z := fun X Y Z h => by field_simp
  refine ⟨⟨hF1, hz⟩, ⟨⟨y0, hB'⟩, w0, hz⟩, ?_, (cn _ _ _ W0).trans (mul_comm _ _)⟩
  rw [key, s2, show g = f by linear_combination -h1]
  field_simp
  try ring

theorem rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.conditions rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.body rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have e0 := ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts])
  exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers],
    (hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := env "d" * 2⁻¹)
      (b := env "e" * 2⁻¹) (mul_ne_zero e0 (inv_ne_zero two_ne_zero))).congr fun v => by
        slope_values [evalWithPowers]
        simp only [(InterpretationLaws.complexWithHeads E).pow.pow_neg_one]
        congr 1
        ring⟩

theorem rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.heads rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.heads]) rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts_holds_complex_with_heads_aux E (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts]))

theorem rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingRealForm.heads rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingRealForm] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff]
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  refine ⟨(2 * f) ^ n, .of_forall fun x hF => ?_⟩
  obtain ⟨hF1, hB⟩ := hF
  obtain ⟨c1, c2, s2⟩ := Section04_07_07.cos_and_sin_eq_half_angle L d e x
  have key : f + g * (FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x) = 2 * f * (FieldInterpretation.real.withHeadInterpretation E).sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by rw [c2]; linear_combination (1 - 2 * (FieldInterpretation.real.withHeadInterpretation E).sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * hc
  rw [key] at hB ⊢
  obtain ⟨w0, hp⟩ := mul_sq_rpow_eq_mul_abs_rpow hB
  have hW := (Real.rpow_pos_of_pos (abs_pos.2 w0) (2 * n)).ne'
  have hd := abs_pos.2 w0
  skip
  rw [hp]
  refine ⟨by first | exact ⟨hF1, .inl hd⟩ | exact ⟨hF1, Q0, .inl hd⟩, by first | exact ⟨hB, .inl hd, hW⟩ | exact ⟨hB, ⟨Q0, .inl hd⟩, hW⟩ | exact ⟨hB, Q0, .inl hd⟩ | exact ⟨hB, ⟨hW, .inl hd⟩⟩ | exact ⟨hB, ⟨Q0, hW⟩, Q0, .inl hd⟩ | exact ⟨hB, hW, Q0, .inl hd⟩ | tauto, ?_, ?_⟩
  · exact mul_inv_cancel_right₀ hW _
  · ring

theorem rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts_holds_complex_with_heads_aux {F' : Expr} {cs : List Condition} (E : HeadInterpretation ℂ)
    (hc0 : ∀ env, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env cs →
      AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.conditions)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) cs rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.body F'
      [((.app1 .sin (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))), (.app2 .mul (.int 2) (.var "n")))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F' rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.result rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hc := hc0 env hc
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hF1, hB'⟩ := hF
  obtain ⟨c1, c2, s2⟩ := Section04_07_07.cos_and_sin_eq_half_angle L d e x
  obtain ⟨h1, e0⟩ := hc
  have key : f + g * (FieldInterpretation.complex.withHeadInterpretation E).cos (d + e * x) = 2 * f * (FieldInterpretation.complex.withHeadInterpretation E).sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by rw [c2]; linear_combination (1 - 2 * (FieldInterpretation.complex.withHeadInterpretation E).sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * h1
  have y0 := L.pow.ne_zero _ _ hB'
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.alg.ne_zero _ _ hz
  have f0 : f ≠ 0 := by
    intro h
    rw [key, h] at y0
    exact y0 (by ring)
  have cn : ∀ X Y Z : ℂ, Y ≠ 0 → X * Y⁻¹ * (Z * Y) = X * Z := fun X Y Z h => by field_simp
  refine ⟨⟨hF1, hz⟩, ⟨⟨y0, hB'⟩, w0, hz⟩, ?_, (cn _ _ _ W0).trans (mul_comm _ _)⟩
  rw [key, s2, show g = -f by linear_combination h1]
  field_simp
  try ring

theorem rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.conditions rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.body rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have e0 := ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts])
  exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers],
    (hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "d" * 2⁻¹)
      (b := env "e" * 2⁻¹) (mul_ne_zero e0 (inv_ne_zero two_ne_zero))).congr fun v => by
        slope_values [evalWithPowers]
        simp only [(InterpretationLaws.complexWithHeads E).pow.pow_neg_one]
        congr 1
        ring⟩

theorem rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.heads rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.heads]) rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts_holds_complex_with_heads_aux E (fun _ h => h) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts]))

end OSR.Rubi
