module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

/-!
# `(d + e x^n)^q (a + b x^n + c x^(2 n))^p` with `y = 1/x` for every exponent

The rules 1.2.3.3 #3 and #4 of Rubi 4.17.3.0 need a negative integer `n`. Their variants `DefinedInput` do not: `x^n = y^(-n)` holds wherever `x^n` has a value, over ℝ and over ℂ, so they hold wherever the integrand has a value. The condition `n2 = 2 n` stays.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput : CalculusRule := { rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution with
  id := rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.id ++ "DefinedInput"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))]
  description := "Rubi 4.17.3.0 1.2.3.3 #3: every n" }

/-- With `y = 1/x`, `x^n = y^(-n)` wherever `x^n` has a value. -/
theorem rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput.conditions rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput.body rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput.result rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput.integrals rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput.substs := by
  refine L.substitution_reciprocal fun env hc => ⟨1, fun t h => ?_⟩
  simp only [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput, rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution] at hc h ⊢
  read_rule at hc h ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at hc h ⊢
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
  refine ⟨t0, ?_, ?_⟩
  · simp_all
  · simp only [r2, r4, q2]
    field_simp

/-- The heads `rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput` uses, with their registered meanings. -/
def rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput.heads : List HeadSemantics := []

theorem rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput_holds_real : rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput.heads], fun E _ => rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput_holds_complex : rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput.heads], fun E _ => rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

def rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput : CalculusRule := { rubi01_02_03_03Rule004TwoBinomialPowersSubstitution with
  id := rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.id ++ "DefinedInput"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))]
  description := "Rubi 4.17.3.0 1.2.3.3 #4: every n" }

/-- With `y = 1/x`, `x^n = y^(-n)` wherever `x^n` has a value. -/
theorem rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput.conditions rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput.body rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput.result rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput.integrals rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput.substs := by
  refine L.substitution_reciprocal fun env hc => ⟨1, fun t h => ?_⟩
  simp only [rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput, rubi01_02_03_03Rule004TwoBinomialPowersSubstitution] at hc h ⊢
  read_rule at hc h ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at hc h ⊢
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
  refine ⟨t0, ?_, ?_⟩
  · simp_all
  · simp only [r2, r4, q2]
    field_simp

/-- The heads `rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput` uses, with their registered meanings. -/
def rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput.heads : List HeadSemantics := []

theorem rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput_holds_real : rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput.heads], fun E _ => rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput_holds_complex : rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput.heads], fun E _ => rubi01_02_03_03Rule004TwoBinomialPowersSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

end OSR.Rubi
