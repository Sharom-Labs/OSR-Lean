module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_04.StatedRules001To011
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.1.4.4: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`InterpretationLaws.substitution_holds_with_locally_constant_factor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (G : I.ext.GivesMeaning ⟨"arith1", "gcd"⟩ Heads.gcdMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.conditions rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.body rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.result rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.integrals rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "n" = n, env "a" = a, env "j" = j, env "b" = b, env "p" = p at hc hF ⊢
  obtain ⟨hn, hm, h0, hi⟩ := hc
  obtain ⟨k, i, l, k0, g1, g2, hi1, hl⟩ := exists_gcd_factorization_of_integers G hm hn h0
  obtain ⟨-, i2, hi2⟩ := hi
  rw [g2] at hi2
  have hi : j = k * i2 := by rw [← hi2]; field_simp
  have k1 : P.pow (k : 𝕜) (-1) = (k : 𝕜)⁻¹ := L.pow.pow_neg_one _
  have k2 : P.powDefined (k : 𝕜) (-1) := by simpa using L.pow.int_defined _ (-1) k0
  simp only [g1, g2, L.pow.pow_int, k1, k2]
  refine ⟨(k : 𝕜)⁻¹, fun v => k * (v ^ k * v⁻¹), ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := L.pow.ne_zero _ _ (show P.powDefined v m by simp only [hv])
  have y0 := zpow_ne_zero k v0
  obtain ⟨w1, w2⟩ := L.pow_eq_pow_zpow_mul_zpow_mul_inv k0 v0 hi1
  obtain ⟨a1, a2⟩ := L.zpow_pow_div_eq_pow k0 v0 hl
  obtain ⟨d1, d2⟩ := L.zpow_pow_div_eq_pow k0 v0 hi
  refine ⟨⟨by simp only [and_self, L.pow.int_defined _ _ v0], hasStrictDerivAt_zpow_of_ne_zero v0 k, mul_ne_zero k0 (mul_ne_zero y0 (inv_ne_zero v0))⟩, ?_, ?_, ?_⟩
  · simp only [k0, one_mul, not_false_eq_true, and_self]
  · simp only [hv, k0, w1, a1, d1, a2, d2, not_false_eq_true, or_true, and_self]
  · rw [w2]
    simp only [a2, d2]
    field_simp

theorem rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads, Heads.greatestCommonDivisor], fun E hE => rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)
    (hE Heads.greatestCommonDivisor (by simp [rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads, Heads.greatestCommonDivisor], fun E hE => rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)
    (hE Heads.greatestCommonDivisor (by simp [rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
