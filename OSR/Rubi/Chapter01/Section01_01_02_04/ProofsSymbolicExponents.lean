module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.1.2.4: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`InterpretationLaws.substitution_holds_with_locally_constant_factor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v, P.powDefined v (env "m") → v ≠ 0 ∧
      P.powDefined (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹) ∧ P.pow v (env "m") = v * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹))
    : SubstitutionHoldsForAllExponents I P "x" cs rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution.body rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution.result rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  have hm := hs env hc
  simp only [rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution] at hF ⊢
  read_rule at hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at hm hF ⊢
  refine ⟨2⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨v0, h1, h2⟩ := hm v (by simp only [hv])
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, by simp, ?_, ?_⟩
  · simp only [hv, h1, and_self]
  · rw [h2]
    field_simp

theorem rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_real : rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution.HoldsForAllExponents .real := by
  refine rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws InterpretationLaws.real (fun env hc v h => ?_)
  simp only [rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution] at hc
  read_rule at hc
  exact InterpretationLaws.real.pow_eq_mul_sq_pow_of_odd hc h

theorem rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_complex : rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws InterpretationLaws.complex (fun env hc v h => ?_)
  simp only [rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution] at hc
  read_rule at hc
  exact InterpretationLaws.complex.pow_eq_mul_sq_pow_of_odd hc h

theorem rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionRealExponents_holds_real : rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionRealExponents.HoldsForAllExponents .real := by
  refine rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws InterpretationLaws.real (fun env hc v h => ?_)
  simp only [rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionRealExponents] at hc
  read_rule at hc
  exact pow_eq_mul_sq_pow_real FieldInterpretation.real.ext hc h

theorem rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by simp [TermIsDefined])
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at hF ⊢
  obtain ⟨ω, hω⟩ := exists_scaled_pow_eq_mul_sq_pow_complex E (e := e) (m := m) (t := t) (hF.mono fun v hv => ⟨by simp only [hv], hv.2⟩)
  refine ⟨ω * 2⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (InterpretationLaws.complexWithHeads E).alg.ne_zero _ _ w1
  rw [w2]
  generalize (PowerExtension.complexWithHeads E).pow (v ^ 2) ((m + 1) * 2⁻¹ + -1 * 1) = Y at *
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, ⟨?_, by field_simp⟩, ?_, by field_simp⟩
  · simp only [hv, w1, w3, v0, mul_eq_zero, OfNat.ofNat_ne_zero, or_self, not_false_eq_true, and_self]
  · simp only [hv, w1, and_self]

theorem rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads], fun E _ => (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_⟩
  simp only [rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at hF ⊢
  obtain ⟨ω, hω⟩ := exists_scaled_pow_eq_mul_sq_pow_real E (e := e) (m := m) (t := t) (hF.mono fun v hv => by simp only [hv])
  refine ⟨ω * 2⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ w1
  rw [w2]
  generalize (PowerExtension.realWithHeads E).pow (v ^ 2) ((m + 1) * 2⁻¹ + -1 * 1) = Y at *
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, ⟨?_, by field_simp⟩, ?_, by field_simp⟩
  · simp only [hv, w1, w3, v0, mul_eq_zero, OfNat.ofNat_ne_zero, or_self, not_false_eq_true, and_self]
  · simp only [hv, w1, and_self]

end OSR.Rubi
