module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

/-!
# `x^m (a + b x^n)^p` with `y = 1/x` for every exponent

The rules 1.1.3.2 #73 and #74 of Rubi 4.17.3.0 need a negative integer `n` or `2 n` and an integer `m`. Their variants `DefinedInput` do not: `x^n = y^(-n)` holds wherever `x^n` has a value, over ℝ and over ℂ, so they hold wherever the integrand has a value.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput : CalculusRule := { rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution.id ++ "DefinedInput"
  conditions := []
  description := "Rubi 4.17.3.0 1.1.3.2 #73: every m and n" }

/-- With `y = 1/x`, `x^n = y^(-n)` and `x^m = (y^(m + 2))⁻¹ y^2` wherever `x^n` and `x^m` have a value. -/
theorem rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput.conditions rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput.body rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput.result rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput.integrals rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput.substs := by
  refine L.substitution_reciprocal fun env hc => ⟨1, fun t h => ?_⟩
  simp only [rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput, rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution] at hc h ⊢
  read_rule at hc h ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc h ⊢
  have hn : P.powDefined t n := by simp only [h]
  have t0 := L.pow.ne_zero _ _ hn
  obtain ⟨r1, r2⟩ := J.inv _ _ hn
  rw [show -n = -1 * n by ring] at r1 r2
  have q1 := L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have q2 := L.pow.pow_int t⁻¹ 2
  push_cast at q1 q2
  have hm : P.powDefined t m := by simp only [h]
  obtain ⟨⟨s1, s2⟩, -⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_⟩
  · simp_all
  · simp only [r2, s2]
    field_simp

/-- The heads `rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput` uses, with their registered meanings. -/
def rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput_holds_real : rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput.heads], fun E _ => rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput_holds_complex : rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput.heads], fun E _ => rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

def rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput : CalculusRule := { rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution.id ++ "DefinedInput"
  conditions := []
  description := "Rubi 4.17.3.0 1.1.3.2 #74: every m and n" }

/-- With `y = 1/x`, `x^n = y^(-n)` and `x^m = (y^(m + 2))⁻¹ y^2` wherever `x^n` and `x^m` have a value. -/
theorem rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput.conditions rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput.body rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput.result rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput.integrals rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput.substs := by
  refine L.substitution_reciprocal fun env hc => ⟨1, fun t h => ?_⟩
  simp only [rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput, rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution] at hc h ⊢
  read_rule at hc h ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2, env "b2" = b2 at hc h ⊢
  have hn : P.powDefined t n := by simp only [h]
  have t0 := L.pow.ne_zero _ _ hn
  obtain ⟨r1, r2⟩ := J.inv _ _ hn
  rw [show -n = -1 * n by ring] at r1 r2
  have q1 := L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have q2 := L.pow.pow_int t⁻¹ 2
  push_cast at q1 q2
  have hm : P.powDefined t m := by simp only [h]
  obtain ⟨⟨s1, s2⟩, -⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_⟩
  · simp_all
  · simp only [r2, s2]
    field_simp

/-- The heads `rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput` uses, with their registered meanings. -/
def rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput_holds_real : rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput.heads], fun E _ => rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput_holds_complex : rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput.heads], fun E _ => rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

end OSR.Rubi
