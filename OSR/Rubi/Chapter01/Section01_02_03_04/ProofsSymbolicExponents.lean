module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules001To022OfXPowerTimesPowersOfBinomialAndTrinomial
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules015To099
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules023To024
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.ReciprocalSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.2.3.4: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`InterpretationLaws.substitution_holds_with_locally_constant_factor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.heads rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by simp [TermIsDefined])
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "d" = d, env "e" = e, env "v0" = v0, env "v1" = v1, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, h1, h2⟩ := hc
  have hu : ∀ v, u0 + u1 * v = u1 * v1⁻¹ * (v0 + v1 * v) := fun v => by field_simp; linear_combination h1
  have c0 : u1 * v1⁻¹ ≠ 0 := fun h0 => (InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ (show (PowerExtension.complexWithHeads E).powDefined (u0 + u1 * t) m by
    have := hF.self_of_nhds; simp only [this]) (by rw [hu, h0, zero_mul])
  obtain ⟨ω, hω⟩ := exists_eventually_pow_eq_const_mul_pow_complex E (m := m) (u := fun v => u0 + u1 * v) (v := fun v => v0 + v1 * v) (x := t) (by fun_prop) c0
    (hF.mono fun v hv => ⟨hu v, by simp only [hv], hv.2⟩)
  refine ⟨ω * v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨w0, w1, w2⟩
  have w3 := (InterpretationLaws.complexWithHeads E).alg.ne_zero _ _ w1
  rw [w2]
  refine ⟨⟨((hasStrictDerivAt_id v).const_mul v1 |>.const_add v0).congr_deriv (mul_one _), h2⟩,
    ⟨⟨by simp only [hv], w1, mul_ne_zero h2 w3⟩, by field_simp⟩, by simp only [hv, w1, and_self, or_true], by field_simp⟩

theorem rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitutionCorrected.heads rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitutionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitutionCorrected.heads], fun E _ => (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_⟩
  simp only [rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution, rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitutionCorrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and] at hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "d" = d, env "e" = e, env "v0" = v0, env "v1" = v1, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, h1, h2⟩ := hc
  have hu : ∀ v, u0 + u1 * v = u1 * v1⁻¹ * (v0 + v1 * v) := fun v => by field_simp; linear_combination h1
  obtain ⟨ω, hω⟩ := exists_eventually_pow_eq_const_mul_abs_pow_real E (m := m) (u := fun v => u0 + u1 * v) (v := fun v => v0 + v1 * v) (x := t) (by fun_prop)
    (hF.mono fun v hv => ⟨hu v, by simp only [hv]⟩)
  refine ⟨ω * v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨w0, w1, w2⟩
  have w3 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ w1
  rw [w2]
  refine ⟨⟨((hasStrictDerivAt_id v).const_mul v1 |>.const_add v0).congr_deriv (mul_one _), h2⟩,
    ⟨⟨by simp only [hv], w1, mul_ne_zero h2 w3⟩, by field_simp⟩, by simp only [hv, w1, and_self, or_true], by field_simp⟩

theorem rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by simp [TermIsDefined])
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul] at hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [m] = k at hc ⊢
  obtain ⟨⟨kd, j, rfl⟩, rfl⟩ := hc
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_complex E (e := f) (d := 1) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], (one_mul (v⁻¹)).symm ▸ reciprocal_mem_slitPlane hv.2⟩)
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (InterpretationLaws.complexWithHeads E).alg.ne_zero _ _ w1
  have hu : (PowerExtension.complexWithHeads E).powDefined (f * v) m := by simp only [hv]
  have e0 : f ≠ 0 := left_ne_zero_of_mul ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (InterpretationLaws.complexWithHeads E).pow_add_two w1
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_reciprocal_neg (.complexWithHeads E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  obtain ⟨d1, f1⟩ := PowerIdentities.pow_reciprocal_neg (.complexWithHeads E) (x := v) (n := 2 * n) (q := -2 * n) (by simp only [hv]) (by ring)
  obtain ⟨⟨g1, g2⟩, g3⟩ := (InterpretationLaws.complexWithHeads E).zpow_mul_scaled_pow_mul_inv_pow j e0 v0 hu w1
  rw [w2, inv_mul_cancel_right₀ w3] at g3
  have g4 := (InterpretationLaws.complexWithHeads E).pow.int_defined f j e0
  rw [(InterpretationLaws.complexWithHeads E).pow.pow_int]
  rw [w2, w5]
  generalize (PowerExtension.complexWithHeads E).pow v⁻¹ m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [kd, g1, g2, g4, v0, not_false_eq_true, or_true, and_self], by linear_combination (-1) * g3⟩, ?_, ?_⟩
  · simp only [hv, d0, d1, f0, f1, w4, w6, not_false_eq_true, and_self, or_true]
  · simp only [f0, f1]
    field_simp

theorem rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionCorrected.heads rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionCorrected.heads], fun E _ => (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_⟩
  simp only [rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution, rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionCorrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true] at hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain rfl := hc
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_real E (e := f) (d := 1) (m := m) (t := t) one_ne_zero (hF.mono fun v hv => by simp only [hv])
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ w1
  have hu : (PowerExtension.realWithHeads E).powDefined (f * v) m := by simp only [hv]
  have e0 : f ≠ 0 := left_ne_zero_of_mul ((InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (InterpretationLaws.realWithHeads E).pow_add_two w1
  rw [sq_abs] at w5
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_reciprocal_neg (.realWithHeads E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  obtain ⟨d1, f1⟩ := PowerIdentities.pow_reciprocal_neg (.realWithHeads E) (x := v) (n := 2 * n) (q := -2 * n) (by simp only [hv]) (by ring)
  rw [w2, w5]
  generalize (PowerExtension.realWithHeads E).pow |v⁻¹| m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨hu, v0, w1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hv, d0, d1, f0, f1, w4, w6, not_false_eq_true, and_self, or_true]
  · simp only [f0, f1]
    field_simp

theorem rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by simp [TermIsDefined])
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul] at hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [m] = k at hc ⊢
  obtain ⟨⟨kd, j, rfl⟩, rfl⟩ := hc
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_complex E (e := f) (d := 1) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], (one_mul (v⁻¹)).symm ▸ reciprocal_mem_slitPlane hv.2⟩)
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (InterpretationLaws.complexWithHeads E).alg.ne_zero _ _ w1
  have hu : (PowerExtension.complexWithHeads E).powDefined (f * v) m := by simp only [hv]
  have e0 : f ≠ 0 := left_ne_zero_of_mul ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (InterpretationLaws.complexWithHeads E).pow_add_two w1
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_reciprocal_neg (.complexWithHeads E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  obtain ⟨d1, f1⟩ := PowerIdentities.pow_reciprocal_neg (.complexWithHeads E) (x := v) (n := 2 * n) (q := -2 * n) (by simp only [hv]) (by ring)
  obtain ⟨⟨g1, g2⟩, g3⟩ := (InterpretationLaws.complexWithHeads E).zpow_mul_scaled_pow_mul_inv_pow j e0 v0 hu w1
  rw [w2, inv_mul_cancel_right₀ w3] at g3
  have g4 := (InterpretationLaws.complexWithHeads E).pow.int_defined f j e0
  rw [(InterpretationLaws.complexWithHeads E).pow.pow_int]
  rw [w2, w5]
  generalize (PowerExtension.complexWithHeads E).pow v⁻¹ m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [kd, g1, g2, g4, v0, not_false_eq_true, or_true, and_self], by linear_combination (-1) * g3⟩, ?_, ?_⟩
  · simp only [hv, d0, d1, f0, f1, w4, w6, not_false_eq_true, and_self, or_true]
  · simp only [f0, f1]
    field_simp

theorem rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads], fun E _ => (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_⟩
  simp only [rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution, rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionCorrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true] at hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain rfl := hc
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_real E (e := f) (d := 1) (m := m) (t := t) one_ne_zero (hF.mono fun v hv => by simp only [hv])
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ w1
  have hu : (PowerExtension.realWithHeads E).powDefined (f * v) m := by simp only [hv]
  have e0 : f ≠ 0 := left_ne_zero_of_mul ((InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (InterpretationLaws.realWithHeads E).pow_add_two w1
  rw [sq_abs] at w5
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_reciprocal_neg (.realWithHeads E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  obtain ⟨d1, f1⟩ := PowerIdentities.pow_reciprocal_neg (.realWithHeads E) (x := v) (n := 2 * n) (q := -2 * n) (by simp only [hv]) (by ring)
  rw [w2, w5]
  generalize (PowerExtension.realWithHeads E).pow |v⁻¹| m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨hu, v0, w1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hv, d0, d1, f0, f1, w4, w6, not_false_eq_true, and_self, or_true]
  · simp only [f0, f1]
    field_simp

theorem rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.conditions rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.body rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.result rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.integrals rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, h1, ⟨-, j, hj⟩, n0⟩ := hc
  have hs : (m + 1) * n⁻¹ + -1 * 1 = ((j - 1 : ℤ) : 𝕜) := by push_cast; linear_combination hj
  have he : m = n * ((j - 1 : ℤ) : 𝕜) + (n - 1) := by
    push_cast; field_simp at hj; linear_combination hj
  refine ⟨P.pow f m * (n * P.pow e ((m + 1) * n⁻¹ + -1 * 1))⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨e1, -, e2⟩ := O.scale _ _ _ h1 (show P.powDefined (f * v) m by simp only [hv])
  have hn : P.powDefined v n := by simp only [hv]
  obtain ⟨u1, u2⟩ := L.alg.pow_eq_pow_pow_mul_pow_sub_one L.pow (j - 1) hn hs he
  obtain ⟨k1, k2, k3⟩ := L.scaled_pow_add_of_integer_exponent ⟨j - 1, hs⟩ (show P.powDefined (e * P.pow v n) q by simp only [hv])
  have k4 := L.alg.ne_zero _ _ k1
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq_add_int (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  simp only [add_assoc q]
  have w2 := (L.alg.mul_int v n 2 hn).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at w2
  norm_cast at w2
  simp only [w2] at hv ⊢
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [e1, k1, n0, k4, mul_eq_zero, or_self, not_false_eq_true, or_true, and_self]
  · simp only [hv, k2, n0, not_false_eq_true, or_true, and_self]
  · rw [e2, u2, k3]
    generalize P.pow e ((m + 1) * n⁻¹ + -1 * 1) = K at *
    field_simp

theorem rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution_holds_real : rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution_holds_complex : rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.conditions rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.body rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.result rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.integrals rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, h1, ⟨-, j, hj⟩, n0⟩ := hc
  have hs : (m + 1) * n⁻¹ + -1 * 1 = ((j - 1 : ℤ) : 𝕜) := by push_cast; linear_combination hj
  have he : m = n * ((j - 1 : ℤ) : 𝕜) + (n - 1) := by
    push_cast; field_simp at hj; linear_combination hj
  refine ⟨P.pow f m * (n * P.pow e ((m + 1) * n⁻¹ + -1 * 1))⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨e1, -, e2⟩ := O.scale _ _ _ h1 (show P.powDefined (f * v) m by simp only [hv])
  have hn : P.powDefined v n := by simp only [hv]
  obtain ⟨u1, u2⟩ := L.alg.pow_eq_pow_pow_mul_pow_sub_one L.pow (j - 1) hn hs he
  obtain ⟨k1, k2, k3⟩ := L.scaled_pow_add_of_integer_exponent ⟨j - 1, hs⟩ (show P.powDefined (e * P.pow v n) q by simp only [hv])
  have k4 := L.alg.ne_zero _ _ k1
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq_add_int (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  simp only [add_assoc q]
  have w2 := (L.alg.mul_int v n 2 hn).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at w2
  norm_cast at w2
  simp only [w2] at hv ⊢
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [e1, k1, n0, k4, mul_eq_zero, or_self, not_false_eq_true, or_true, and_self]
  · simp only [hv, k2, n0, not_false_eq_true, or_true, and_self]
  · rw [e2, u2, k3]
    generalize P.pow e ((m + 1) * n⁻¹ + -1 * 1) = K at *
    field_simp

theorem rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution_holds_real : rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution_holds_complex : rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (G : I.ext.GivesMeaning ⟨"arith1", "gcd"⟩ Heads.gcdMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.result rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, hn, hm, h0⟩ := hc
  obtain ⟨k, i, l, k0, g1, g2, hi1, hl⟩ := exists_gcd_factorization_of_integers G hm hn h0
  simp only [g1, g2, L.pow.pow_int]
  refine ⟨(k : 𝕜)⁻¹, fun v => k * (v ^ k * v⁻¹), ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := L.pow.ne_zero _ _ (show P.powDefined v m by simp only [hv])
  have y0 := zpow_ne_zero k v0
  obtain ⟨w1, w2⟩ := L.pow_eq_pow_zpow_mul_zpow_mul_inv k0 v0 hi1
  obtain ⟨a1, a2⟩ := L.zpow_pow_div_eq_pow k0 v0 hl
  obtain ⟨b1, b2⟩ := L.zpow_pow_div_eq_pow (e := 2 * n) (i := 2 * l) k0 v0 (by rw [hl]; push_cast; ring)
  refine ⟨⟨by simp only [and_self, L.pow.int_defined _ _ v0], hasStrictDerivAt_zpow_of_ne_zero v0 k, mul_ne_zero k0 (mul_ne_zero y0 (inv_ne_zero v0))⟩, ?_, ?_, ?_⟩
  · simp only [k0, one_mul, not_false_eq_true, and_self]
  · simp only [hv, k0, w1, a1, b1, a2, b2, not_false_eq_true, or_true, and_self]
  · rw [w2]
    simp only [a2, b2]
    field_simp

theorem rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads, Heads.greatestCommonDivisor], fun E hE => rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)
    (hE Heads.greatestCommonDivisor (by simp [rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads, Heads.greatestCommonDivisor], fun E hE => rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)
    (hE Heads.greatestCommonDivisor (by simp [rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (G : I.ext.GivesMeaning ⟨"arith1", "gcd"⟩ Heads.gcdMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution.body rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution.result rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, hn, hm, h0⟩ := hc
  obtain ⟨k, i, l, k0, g1, g2, hi1, hl⟩ := exists_gcd_factorization_of_integers G hm hn h0
  simp only [g1, g2, L.pow.pow_int]
  refine ⟨(k : 𝕜)⁻¹, fun v => k * (v ^ k * v⁻¹), ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := L.pow.ne_zero _ _ (show P.powDefined v m by simp only [hv])
  have y0 := zpow_ne_zero k v0
  obtain ⟨w1, w2⟩ := L.pow_eq_pow_zpow_mul_zpow_mul_inv k0 v0 hi1
  obtain ⟨a1, a2⟩ := L.zpow_pow_div_eq_pow k0 v0 hl
  obtain ⟨b1, b2⟩ := L.zpow_pow_div_eq_pow (e := 2 * n) (i := 2 * l) k0 v0 (by rw [hl]; push_cast; ring)
  refine ⟨⟨by simp only [and_self, L.pow.int_defined _ _ v0], hasStrictDerivAt_zpow_of_ne_zero v0 k, mul_ne_zero k0 (mul_ne_zero y0 (inv_ne_zero v0))⟩, ?_, ?_, ?_⟩
  · simp only [k0, one_mul, not_false_eq_true, and_self]
  · simp only [hv, k0, w1, a1, b1, a2, b2, not_false_eq_true, or_true, and_self]
  · rw [w2]
    simp only [a2, b2]
    field_simp

theorem rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.greatestCommonDivisor], fun E hE => rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)
    (hE Heads.greatestCommonDivisor (by simp [rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.greatestCommonDivisor], fun E hE => rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)
    (hE Heads.greatestCommonDivisor (by simp [rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
