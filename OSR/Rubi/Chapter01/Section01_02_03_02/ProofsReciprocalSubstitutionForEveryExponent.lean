module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

/-!
# `x^m (a + b x^n + c x^(2 n))^p` with `y = 1/x` for every exponent

The rule 1.2.3.2 #27 of Rubi 4.17.3.0 needs a negative integer `n` and an integer `m`. Its variant `DefinedInput` does not: `x^n = y^(-n)` holds wherever `x^n` has a value, over ℝ and over ℂ, so it holds wherever the integrand has a value. The condition `n2 = 2 n` stays.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput : CalculusRule := { rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution with
  id := rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution.id ++ "DefinedInput"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))]
  description := "Rubi 4.17.3.0 1.2.3.2 #27: every m and n" }

/-- With `y = 1/x`, `x^n = y^(-n)` and `x^m = (y^(m + 2))⁻¹ y^2` wherever `x^n` and `x^m` have a value. -/
theorem rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput.conditions rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput.body rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput.result rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput.integrals rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput.substs := by
  refine L.substitution_reciprocal fun env hc => ⟨1, fun t h => ?_⟩
  simp only [rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput, rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution] at hc h ⊢
  read_rule at hc h ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at hc h ⊢
  have hn : P.powDefined t n := by simp only [h]
  have t0 := L.pow.ne_zero _ _ hn
  obtain ⟨r1, r2⟩ := J.inv _ _ hn
  rw [show -n = -1 * n by ring] at r1 r2
  have q1 := L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have q2 := L.pow.pow_int t⁻¹ 2
  push_cast at q1 q2
  have hn2 : P.powDefined t n2 := by simp only [h]
  obtain ⟨r3, r4⟩ := J.inv _ _ hn2
  rw [show -n2 = -2 * n by rw [hc]; ring] at r3 r4
  have hm : P.powDefined t m := by simp only [h]
  obtain ⟨⟨s1, s2⟩, -⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_⟩
  · simp_all
  · simp only [r2, r4, s2]
    field_simp

/-- The heads `rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput` uses, with their registered meanings. -/
def rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput.heads : List HeadSemantics := []

theorem rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput_holds_real : rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput.heads], fun E _ => rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput_holds_complex : rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput.heads], fun E _ => rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

end OSR.Rubi
