module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules027To044
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.2.2.2: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`InterpretationLaws.substitution_holds_with_locally_constant_factor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitution.heads rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitution.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by simp [TermIsDefined])
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "a" = a, env "b" = b, env "v0" = v0, env "v1" = v1, env "c" = c, env "p" = p at hc hF ⊢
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
  have e4 : ∀ z, (PowerExtension.complexWithHeads E).pow z (2 * 2) = z ^ 4 := fun z => by
    have := (InterpretationLaws.complexWithHeads E).pow.pow_int z 4; norm_num at this ⊢; exact_mod_cast this
  have d4 : (∃ n : ℤ, (2 * 2 : ℂ) = n ∧ (n < 0 → ¬v0 + v1 * v = 0)) := ⟨4, by norm_num, by norm_num⟩
  simp only [e4]
  refine ⟨⟨((hasStrictDerivAt_id v).const_mul v1 |>.const_add v0).congr_deriv (mul_one _), h2⟩,
    ⟨⟨by simp only [hv], w1, mul_ne_zero h2 w3⟩, by field_simp⟩, by simp only [hv, w1, d4, true_or, and_self], by field_simp⟩

theorem rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitutionCorrected.heads rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitutionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitutionCorrected.heads], fun E _ => (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_⟩
  simp only [rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitution, rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitutionCorrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and] at hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "a" = a, env "b" = b, env "v0" = v0, env "v1" = v1, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨h1, h2⟩ := hc
  have hu : ∀ v, u0 + u1 * v = u1 * v1⁻¹ * (v0 + v1 * v) := fun v => by field_simp; linear_combination h1
  obtain ⟨ω, hω⟩ := exists_eventually_pow_eq_const_mul_abs_pow_real E (m := m) (u := fun v => u0 + u1 * v) (v := fun v => v0 + v1 * v) (x := t) (by fun_prop)
    (hF.mono fun v hv => ⟨hu v, by simp only [hv]⟩)
  refine ⟨ω * v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨w0, w1, w2⟩
  have w3 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ w1
  rw [w2]
  have e4 : ∀ z, (PowerExtension.realWithHeads E).pow z (2 * 2) = z ^ 4 := fun z => by
    have := (InterpretationLaws.realWithHeads E).pow.pow_int z 4; norm_num at this ⊢; exact_mod_cast this
  have d4 : (∃ n : ℤ, (2 * 2 : ℝ) = n ∧ (n < 0 → ¬v0 + v1 * v = 0)) := ⟨4, by norm_num, by norm_num⟩
  simp only [e4]
  refine ⟨⟨((hasStrictDerivAt_id v).const_mul v1 |>.const_add v0).congr_deriv (mul_one _), h2⟩,
    ⟨⟨by simp only [hv], w1, mul_ne_zero h2 w3⟩, by field_simp⟩, by simp only [hv, w1, d4, true_or, and_self], by field_simp⟩

theorem rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v, P.powDefined v (env "m") → v ≠ 0 ∧
      P.powDefined (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹) ∧ P.pow v (env "m") = v * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹))
    : SubstitutionHoldsForAllExponents I P "x" cs rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution.body rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution.result rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution.integrals rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  have hm := hs env hc
  simp only [rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution] at hF ⊢
  read_rule at hF ⊢
  generalize env "m" = m, env "b" = b, env "c" = c, env "p" = p at hm hF ⊢
  refine ⟨2⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨v0, h1, h2⟩ := hm v (by simp only [hv])
  have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, by simp, ?_, ?_⟩
  · simp only [hv, h4, h1, and_self]
  · rw [h2, h4]
    field_simp

theorem rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution_holds_real : rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution.HoldsForAllExponents .real := by
  refine rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution_holds_of_laws InterpretationLaws.real (fun env hc v h => ?_)
  simp only [rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution] at hc
  read_rule at hc
  exact InterpretationLaws.real.pow_eq_mul_sq_pow_of_odd hc h

theorem rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution_holds_complex : rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution_holds_of_laws InterpretationLaws.complex (fun env hc v h => ?_)
  simp only [rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution] at hc
  read_rule at hc
  exact InterpretationLaws.complex.pow_eq_mul_sq_pow_of_odd hc h

theorem rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitutionRealExponents_holds_real : rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitutionRealExponents.HoldsForAllExponents .real := by
  refine rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution_holds_of_laws InterpretationLaws.real (fun env hc v h => ?_)
  simp only [rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitutionRealExponents] at hc
  read_rule at hc
  exact pow_eq_mul_sq_pow_real FieldInterpretation.real.ext hc h

end OSR.Rubi
