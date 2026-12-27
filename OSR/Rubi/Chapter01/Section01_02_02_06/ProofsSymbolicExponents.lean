module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_06.StatedRules001To007AndUnreleasedRules007To009AndVersion4_16Rule003
public import OSR.Rubi.Chapter01.Section01_02_02_06.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.2.2.6: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`InterpretationLaws.substitution_holds_with_locally_constant_factor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v, P.powDefined v (env "m") → v ≠ 0 ∧
      P.powDefined (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹) ∧ P.pow v (env "m") = v * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹))
    : SubstitutionHoldsForAllExponents I P "x" cs rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution.body rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution.integrals rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  have hm := hs env hc
  simp only [rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution] at hF ⊢
  read_rule at hF ⊢
  have hsq : ∀ v, P.pow v 2 = v ^ 2 := fun v => by simpa using L.pow.pow_int v 2
  simp only [hsq] at hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at hm hF ⊢
  refine ⟨2⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨v0, h1, h2⟩ := hm v (by simp only [hv])
  have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, by simp, ?_, ?_⟩
  · simp only [hv, h4, h1, and_self]
  · rw [h2, h4]
    field_simp

theorem rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution.heads rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution.heads], fun E _ => rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (fun env hc v h => ?_)⟩
  simp only [rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution] at hc
  read_rule at hc
  exact (InterpretationLaws.realWithHeads E).pow_eq_mul_sq_pow_of_odd hc h

theorem rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution.heads rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution.heads], fun E _ => rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (fun env hc v h => ?_)⟩
  simp only [rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution] at hc
  read_rule at hc
  exact (InterpretationLaws.complexWithHeads E).pow_eq_mul_sq_pow_of_odd hc h

theorem rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionRealExponents_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionRealExponents.heads rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionRealExponents .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionRealExponents.heads], fun E _ => rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (fun env hc v h => ?_)⟩
  simp only [rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionRealExponents] at hc
  read_rule at hc
  exact pow_eq_mul_sq_pow_real E hc h

end OSR.Rubi
