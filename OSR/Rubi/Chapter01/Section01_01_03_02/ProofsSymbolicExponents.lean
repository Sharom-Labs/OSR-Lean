module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules002To112AndUnreleasedRules107To108
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules017To018
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.ReciprocalSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.1.3.2: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`InterpretationLaws.substitution_holds_with_locally_constant_factor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule112LinearPowerTimesPowerOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule112LinearPowerTimesPowerOfBinomialInLinearSubstitution.heads rubi01_01_03_02Rule112LinearPowerTimesPowerOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule112LinearPowerTimesPowerOfBinomialInLinearSubstitution.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by simp [TermIsDefined])
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_01_03_02Rule112LinearPowerTimesPowerOfBinomialInLinearSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "a" = a, env "b" = b, env "v0" = v0, env "v1" = v1, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨h1, h2⟩ := hc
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
    ⟨⟨by simp only [hv], w1, mul_ne_zero h2 w3⟩, by field_simp⟩, by simp only [hv, w1, and_self], by field_simp⟩

theorem rubi01_01_03_02Rule112LinearPowerTimesPowerOfBinomialInLinearSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule112LinearPowerTimesPowerOfBinomialInLinearSubstitutionCorrected.heads rubi01_01_03_02Rule112LinearPowerTimesPowerOfBinomialInLinearSubstitutionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule112LinearPowerTimesPowerOfBinomialInLinearSubstitutionCorrected.heads], fun E _ => (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_⟩
  simp only [rubi01_01_03_02Rule112LinearPowerTimesPowerOfBinomialInLinearSubstitution, rubi01_01_03_02Rule112LinearPowerTimesPowerOfBinomialInLinearSubstitutionCorrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and] at hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "a" = a, env "b" = b, env "v0" = v0, env "v1" = v1, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨h1, h2⟩ := hc
  have hu : ∀ v, u0 + u1 * v = u1 * v1⁻¹ * (v0 + v1 * v) := fun v => by field_simp; linear_combination h1
  obtain ⟨ω, hω⟩ := exists_eventually_pow_eq_const_mul_abs_pow_real E (m := m) (u := fun v => u0 + u1 * v) (v := fun v => v0 + v1 * v) (x := t) (by fun_prop)
    (hF.mono fun v hv => ⟨hu v, by simp only [hv]⟩)
  refine ⟨ω * v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨w0, w1, w2⟩
  have w3 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ w1
  rw [w2]
  refine ⟨⟨((hasStrictDerivAt_id v).const_mul v1 |>.const_add v0).congr_deriv (mul_one _), h2⟩,
    ⟨⟨by simp only [hv], w1, mul_ne_zero h2 w3⟩, by field_simp⟩, by simp only [hv, w1, and_self], by field_simp⟩

theorem rubi01_01_03_02Rule077XPowerTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule077XPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_02Rule077XPowerTimesBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule077XPowerTimesBinomialPowerSubstitution.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by simp [TermIsDefined])
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_01_03_02Rule077XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul] at hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_complex E (e := c) (d := 1) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], (one_mul (v⁻¹)).symm ▸ reciprocal_mem_slitPlane hv.2⟩)
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (InterpretationLaws.complexWithHeads E).alg.ne_zero _ _ w1
  have hu : (PowerExtension.complexWithHeads E).powDefined (c * v) m := by simp only [hv]
  have e0 : c ≠ 0 := left_ne_zero_of_mul ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (InterpretationLaws.complexWithHeads E).pow_add_two w1
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_reciprocal_neg (.complexWithHeads E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  have g1 := (InterpretationLaws.complexWithHeads E).shift (e := m + 1) 1 1 hu rfl (by push_cast; ring) rfl
  have g2 := (InterpretationLaws.complexWithHeads E).shift (e := m + 1) 1 1 w1 rfl (by push_cast; ring) rfl
  simp only [zpow_one] at g1 g2
  rw [g1.2, g2.2]
  rw [w2, w5]
  generalize (PowerExtension.complexWithHeads E).pow v⁻¹ m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨⟨e0, g1.1⟩, v0, g2.1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hv, d0, f0, w4, w6, not_false_eq_true, and_self, or_true]
  · rw [f0]
    field_simp

theorem rubi01_01_03_02Rule077XPowerTimesBinomialPowerSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule077XPowerTimesBinomialPowerSubstitutionCorrected.heads rubi01_01_03_02Rule077XPowerTimesBinomialPowerSubstitutionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule077XPowerTimesBinomialPowerSubstitutionCorrected.heads], fun E _ => (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_⟩
  simp only [rubi01_01_03_02Rule077XPowerTimesBinomialPowerSubstitution, rubi01_01_03_02Rule077XPowerTimesBinomialPowerSubstitutionCorrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true] at hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_real E (e := c) (d := 1) (m := m) (t := t) one_ne_zero (hF.mono fun v hv => by simp only [hv])
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ w1
  have hu : (PowerExtension.realWithHeads E).powDefined (c * v) m := by simp only [hv]
  have e0 : c ≠ 0 := left_ne_zero_of_mul ((InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (InterpretationLaws.realWithHeads E).pow_add_two w1
  rw [sq_abs] at w5
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_reciprocal_neg (.realWithHeads E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  rw [w2, w5]
  generalize (PowerExtension.realWithHeads E).pow |v⁻¹| m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨hu, v0, w1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hv, d0, f0, w4, w6, not_false_eq_true, and_self, or_true]
  · rw [f0]
    field_simp

theorem rubi01_01_03_02Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule078XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_01_03_02Rule078XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule078XPowerTimesTwoBinomialPowersSubstitution.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by simp [TermIsDefined])
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_01_03_02Rule078XPowerTimesTwoBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul] at hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2, env "b2" = b2 at hc hF ⊢
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_complex E (e := c) (d := 1) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], (one_mul (v⁻¹)).symm ▸ reciprocal_mem_slitPlane hv.2⟩)
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (InterpretationLaws.complexWithHeads E).alg.ne_zero _ _ w1
  have hu : (PowerExtension.complexWithHeads E).powDefined (c * v) m := by simp only [hv]
  have e0 : c ≠ 0 := left_ne_zero_of_mul ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (InterpretationLaws.complexWithHeads E).pow_add_two w1
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_reciprocal_neg (.complexWithHeads E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  have g1 := (InterpretationLaws.complexWithHeads E).shift (e := m + 1) 1 1 hu rfl (by push_cast; ring) rfl
  have g2 := (InterpretationLaws.complexWithHeads E).shift (e := m + 1) 1 1 w1 rfl (by push_cast; ring) rfl
  simp only [zpow_one] at g1 g2
  rw [g1.2, g2.2]
  rw [w2, w5]
  generalize (PowerExtension.complexWithHeads E).pow v⁻¹ m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨⟨e0, g1.1⟩, v0, g2.1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hv, d0, f0, w4, w6, not_false_eq_true, and_self, or_true]
  · rw [f0]
    field_simp

theorem rubi01_01_03_02Rule078XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule078XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads rubi01_01_03_02Rule078XPowerTimesTwoBinomialPowersSubstitutionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule078XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads], fun E _ => (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_⟩
  simp only [rubi01_01_03_02Rule078XPowerTimesTwoBinomialPowersSubstitution, rubi01_01_03_02Rule078XPowerTimesTwoBinomialPowersSubstitutionCorrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true] at hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2, env "b2" = b2 at hc hF ⊢
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_real E (e := c) (d := 1) (m := m) (t := t) one_ne_zero (hF.mono fun v hv => by simp only [hv])
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ w1
  have hu : (PowerExtension.realWithHeads E).powDefined (c * v) m := by simp only [hv]
  have e0 : c ≠ 0 := left_ne_zero_of_mul ((InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (InterpretationLaws.realWithHeads E).pow_add_two w1
  rw [sq_abs] at w5
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_reciprocal_neg (.realWithHeads E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  rw [w2, w5]
  generalize (PowerExtension.realWithHeads E).pow |v⁻¹| m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨hu, v0, w1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hv, d0, f0, w4, w6, not_false_eq_true, and_self, or_true]
  · rw [f0]
    field_simp

theorem rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (G : I.ext.GivesMeaning ⟨"arith1", "gcd"⟩ Heads.gcdMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution.conditions rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution.body rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution.result rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨hn, hm, h0⟩ := hc
  obtain ⟨k, i, l, k0, g1, g2, hi1, hl⟩ := exists_gcd_factorization_of_integers G hm hn h0
  simp only [g1, g2, L.pow.pow_int]
  refine ⟨(k : 𝕜)⁻¹, fun v => k * (v ^ k * v⁻¹), ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := L.pow.ne_zero _ _ (show P.powDefined v m by simp only [hv])
  have y0 := zpow_ne_zero k v0
  obtain ⟨w1, w2⟩ := L.pow_eq_pow_zpow_mul_zpow_mul_inv k0 v0 hi1
  obtain ⟨a1, a2⟩ := L.zpow_pow_div_eq_pow k0 v0 hl
  refine ⟨⟨by simp only [and_self, L.pow.int_defined _ _ v0], hasStrictDerivAt_zpow_of_ne_zero v0 k, mul_ne_zero k0 (mul_ne_zero y0 (inv_ne_zero v0))⟩, ?_, ?_, ?_⟩
  · simp only [k0, one_mul, not_false_eq_true, and_self]
  · simp only [hv, k0, w1, a1, a2, not_false_eq_true, or_true, and_self]
  · rw [w2]
    simp only [a2]
    field_simp

theorem rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution.heads, Heads.greatestCommonDivisor], fun E hE => rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)
    (hE Heads.greatestCommonDivisor (by simp [rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution.heads, Heads.greatestCommonDivisor], fun E hE => rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)
    (hE Heads.greatestCommonDivisor (by simp [rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

/-- Use the printed substitution when its new inner power has an integral exponent. -/
def rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent : CalculusRule := { rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution with
  id := "integration.rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent"
  conditions := rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution.conditions ++ [.int (.app2 .mul (.var "n")
    (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int 2) (.var "n"))])) (.int (-1))))]
  description := "Substitution with an integral quotient exponent for the new inner power" }

/-- The substitution uses the original greatest-common-divisor head. -/
noncomputable def rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent.heads : List HeadSemantics := rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution.heads

theorem rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (G : I.ext.GivesMeaning ⟨"arith1", "gcd"⟩ Heads.gcdMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent.conditions rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent.body rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent.result rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent.integrals rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent, rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution, List.cons_append, List.nil_append] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨-, hn, -, hm, -, -, -, -, n0, -, -, -, hInt⟩ := hc
  obtain ⟨k, i, _, k0, g1, g2, hi1, -⟩ :=
    exists_gcd_factorization_of_integers G hm hn (.inr (mul_ne_zero (by norm_num) n0))
  simp only [g2, L.pow.pow_neg_one] at hInt
  obtain ⟨l, hl⟩ := hInt.2
  have en : n = k * l := by field_simp at hl; linear_combination hl
  simp only [g1, g2, L.pow.pow_int, L.pow.pow_neg_one]
  refine ⟨(k : 𝕜)⁻¹, fun v => k * (v ^ k * v⁻¹), ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := L.pow.ne_zero _ _ (show P.powDefined v m by simp only [hv])
  have y0 := zpow_ne_zero k v0
  obtain ⟨w1, w2⟩ := L.pow_eq_pow_zpow_mul_zpow_mul_inv k0 v0 hi1
  obtain ⟨hnDef, hnVal⟩ := L.zpow_pow_div_eq_pow k0 v0 en
  refine ⟨⟨by simp only [and_self, L.pow.int_defined _ _ v0], hasStrictDerivAt_zpow_of_ne_zero v0 k, mul_ne_zero k0 (mul_ne_zero y0 (inv_ne_zero v0))⟩, ?_, ?_, ?_⟩
  · simp only [k0, one_mul, not_false_eq_true, and_self]
  · simp only [hv, k0, w1, hnDef, hnVal, not_false_eq_true, or_true, and_self]
  · rw [w2]
    simp only [hnVal]
    field_simp

/-- Instance: `m = 1`, `n = 2`, `p = 1/2`, `a1 = a2 = b1 = 1`, `b2 = -1`, at `x = 1/2`. -/
theorem rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent.heads rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent.heads, rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.greatestCommonDivisor], fun E hE => rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent_holds_of_laws (InterpretationLaws.realWithHeads E)
    (hE Heads.greatestCommonDivisor (by simp [rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent.heads, rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

/-- Instance: `m = 1`, `n = 2`, `p = 1/2`, `a1 = a2 = b1 = 1`, `b2 = -1`, at `x = 1/2`. -/
theorem rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent.heads rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent.heads, rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.greatestCommonDivisor], fun E hE => rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent_holds_of_laws (InterpretationLaws.complexWithHeads E)
    (hE Heads.greatestCommonDivisor (by simp [rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionIntegralQuotientExponent.heads, rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
