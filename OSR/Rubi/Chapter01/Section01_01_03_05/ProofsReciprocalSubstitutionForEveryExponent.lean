module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedRules001To018
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

/-!
# `(a + b x^n)^p (c + d x^n)^q (e + f x^n)^r` with `y = 1/x` for every exponent

The rule 1.1.3.5 #14 of Rubi 4.17.3.0 needs a negative integer `n`. Its variant `DefinedInput` does not: `x^n = y^(-n)` holds wherever `x^n` has a value, over ℝ and over ℂ, so it holds wherever the integrand has a value.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput : CalculusRule := { rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution with
  id := rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.id ++ "DefinedInput"
  conditions := []
  description := "Rubi 4.17.3.0 1.1.3.5 #14: every n" }

/-- With `y = 1/x`, `x^n = y^(-n)` wherever `x^n` has a value. -/
theorem rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput.conditions rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput.body rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput.result rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput.integrals rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput.substs := by
  refine L.substitution_reciprocal fun env hc => ⟨1, fun t h => ?_⟩
  simp only [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput, rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution] at hc h ⊢
  read_rule at hc h ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f, env "r" = r at hc h ⊢
  have hn : P.powDefined t n := by simp only [h]
  have t0 := L.pow.ne_zero _ _ hn
  obtain ⟨r1, r2⟩ := J.inv _ _ hn
  rw [show -n = -1 * n by ring] at r1 r2
  have q1 := L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have q2 := L.pow.pow_int t⁻¹ 2
  push_cast at q1 q2
  refine ⟨t0, ?_, ?_⟩
  · simp_all
  · simp only [r2, q2]
    field_simp

/-- The heads `rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput` uses, with their registered meanings. -/
def rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput.heads : List HeadSemantics := []

theorem rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput_holds_real : rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput.heads], fun E _ => rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput_holds_complex : rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput.heads], fun E _ => rubi01_01_03_05Rule014ThreeBinomialPowersSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

end OSR.Rubi
