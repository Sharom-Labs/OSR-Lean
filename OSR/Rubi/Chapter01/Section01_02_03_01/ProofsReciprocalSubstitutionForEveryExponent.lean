module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_01.StatedRules001To010AndVersion4_16Rules001To008
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

/-!
# `(a + b x^n + c x^(2 n))^p` with `y = 1/x` for every exponent

The rule 1.2.3.1 #3 of Rubi 4.17.3.0 needs a negative integer `n`. Its variant `DefinedInput` does not: `x^n = y^(-n)` holds wherever `x^n` has a value, over ℝ and over ℂ, so it holds wherever the integrand has a value. The condition `n2 = 2 n` stays.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput : CalculusRule := { rubi01_02_03_01Rule003TrinomialPowerSubstitution with
  id := rubi01_02_03_01Rule003TrinomialPowerSubstitution.id ++ "DefinedInput"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))]
  description := "Rubi 4.17.3.0 1.2.3.1 #3: every n" }

/-- With `y = 1/x`, `x^n = y^(-n)` wherever `x^n` has a value. -/
theorem rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput.conditions rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput.body rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput.result rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput.integrals rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput.substs := by
  refine L.substitution_reciprocal fun env hc => ⟨1, fun t h => ?_⟩
  simp only [rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput, rubi01_02_03_01Rule003TrinomialPowerSubstitution] at hc h ⊢
  read_rule at hc h ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at hc h ⊢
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

/-- The heads `rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput` uses, with their registered meanings. -/
def rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput.heads : List HeadSemantics := []

theorem rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput_holds_real : rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput.heads], fun E _ => rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput_holds_complex : rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput.heads], fun E _ => rubi01_02_03_01Rule003TrinomialPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

end OSR.Rubi
