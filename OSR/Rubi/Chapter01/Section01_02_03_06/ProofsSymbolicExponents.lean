module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRules001To022AndUnreleasedRule022AndVersion4_16Rules011To019
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRules009To026
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.2.3.6: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`InterpretationLaws.substitution_holds_with_locally_constant_factor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution.heads rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by simp [TermIsDefined])
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "v0" = v0, env "v1" = v1, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n2" = n2 at hc hF ⊢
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

theorem rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitutionCorrected.heads rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitutionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitutionCorrected.heads], fun E _ => (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_⟩
  simp only [rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution, rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitutionCorrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and] at hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "v0" = v0, env "v1" = v1, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n2" = n2 at hc hF ⊢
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

theorem rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (G : I.ext.GivesMeaning ⟨"arith1", "gcd"⟩ Heads.gcdMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.result rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, hn, hm, h0⟩ := hc
  obtain ⟨k, i, l, k0, g1, g2, hi1, hl⟩ := exists_gcd_factorization_of_integers G hm hn h0
  have k1 : P.pow (k : 𝕜) (-1) = (k : 𝕜)⁻¹ := L.pow.pow_neg_one _
  have k2 : P.powDefined (k : 𝕜) (-1) := by simpa using L.pow.int_defined _ (-1) k0
  simp only [g1, g2, L.pow.pow_int, k1, k2]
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

theorem rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads, Heads.greatestCommonDivisor], fun E hE => rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)
    (hE Heads.greatestCommonDivisor (by simp [rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads, Heads.greatestCommonDivisor], fun E hE => rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)
    (hE Heads.greatestCommonDivisor (by simp [rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
