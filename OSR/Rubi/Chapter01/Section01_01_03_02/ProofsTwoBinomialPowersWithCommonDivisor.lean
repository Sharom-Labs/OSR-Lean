module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules017To018
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def twoBinomialCommonOrder : Expr :=
  .head ⟨"arith1", "gcd"⟩ (.args [.app2 .add (.var "m") (.int 1), .var "n"])

def twoBinomialMappedBinomial (a b : String) : Expr :=
  .pow (.app2 .add (.var a) (.app2 .mul (.var b)
    (.pow (.var "x") (.app2 .mul (.var "n") (.pow twoBinomialCommonOrder (.int (-1))))))) (.var "p")

/-- Use `gcd(m+1,n)` instead of `gcd(m+1,2n)`, so the transformed order is integral. -/
def rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders : CalculusRule :=
  { rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution with
    id := "integration.rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders"
    result := .app2 .mul (.app2 .mul (.int 1) (.pow twoBinomialCommonOrder (.int (-1)))) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul
      (.pow (.var "x") (.app2 .add
        (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow twoBinomialCommonOrder (.int (-1))))
        (.app2 .mul (.int (-1)) (.int 1)))) (twoBinomialMappedBinomial "a1" "b1")) (twoBinomialMappedBinomial "a2" "b2"))]
    substs := [("I1", .pow (.var "x") twoBinomialCommonOrder)]
    conditions := [.int (.var "n"), .int (.var "m"),
      .or (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (.ne (.var "n") (.int 0))] }

noncomputable def rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders.heads : List HeadSemantics := rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution.heads

private theorem rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (G : I.ext.GivesMeaning ⟨"arith1", "gcd"⟩ Heads.gcdMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders.conditions rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders.body rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders.result rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders.integrals rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders, rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution, twoBinomialCommonOrder, twoBinomialMappedBinomial] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨hn, hm, n0⟩ := hc
  obtain ⟨k, i, l, k0, g1, g2, hi1, en⟩ := exists_gcd_factorization_of_integers G hm hn n0
  simp only [g1, g2, L.pow.pow_int]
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


theorem rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders.heads rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders.heads, rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.greatestCommonDivisor], fun E hE => rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders_holds_of_laws (InterpretationLaws.realWithHeads E)
    (hE Heads.greatestCommonDivisor (by simp [rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders.heads, rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩


theorem rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders.heads rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders.heads, rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.greatestCommonDivisor], fun E hE => rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders_holds_of_laws (InterpretationLaws.complexWithHeads E)
    (hE Heads.greatestCommonDivisor (by simp [rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitutionWithCommonDivisorOfOrders.heads, rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
