module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules014To055AndUnreleasedRule065AndVersion4_16Rules050To051
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsMonomialRootForEveryExponent

/-! # The monomial-root substitution at integer inner order

The two releases use the same inner-root substitution. Their written
integer-product selector also accepts integer `n`. There the source
need not avoid the cut of the substituted root. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The numerical integer-product selector of the written substitution.
The nonidentity of the substitution is a syntactic match test. -/
def rubi01_01_03_01Rule053BinomialPowerSubstitutionAsWritten : CalculusRule :=
  { rubi01_01_03_01Rule053BinomialPowerSubstitution with
    id := rubi01_01_03_01Rule053BinomialPowerSubstitution.id ++ "AsWritten"
    conditions := [.int (.app2 .mul (.var "n") (.var "q"))] }

noncomputable def rubi01_01_03_01Rule053BinomialPowerSubstitutionAsWritten.heads : List HeadSemantics :=
  rubi01_01_03_01Rule053BinomialPowerSubstitution.heads

/-- Over ℂ, at `q = 2`, `n = p = b = c = 1`, the others `0`, and `x = i`: the integrand is `-1`, and `y = (x^2)^(1/2)` has no value. -/
theorem rubi01_01_03_01Rule053BinomialPowerSubstitutionAsWritten_not_holds_complex : ¬rubi01_01_03_01Rule053BinomialPowerSubstitutionAsWritten.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule053BinomialPowerSubstitutionAsWritten.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  refine rubi01_01_03_01Rule053BinomialPowerSubstitutionSample_not_substitution (InterpretationLaws.complexWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) one_ne_zero Complex.I_ne_zero
    (not_powDefined_sqrt_sq_I _) (fun k hk => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_01Rule053BinomialPowerSubstitutionAsWritten, List.mem_singleton] at hk
  subst k
  simp [rubi01_01_03_01Rule053BinomialPowerSubstitutionSample, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers]

/-- The numerical integer-product selector of the written substitution.
The nonidentity of the substitution is a syntactic match test. -/
def rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAsWritten : CalculusRule :=
  { rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution with
    id := rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.id ++ "AsWritten"
    conditions := [.int (.app2 .mul (.var "n") (.var "q"))] }

noncomputable def rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAsWritten.heads : List HeadSemantics :=
  rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.heads

/-- Over ℂ, at `q = 2`, `n = p = b = c = 1`, the others `0`, and `x = i`: the integrand is `-1`, and `y = (x^2)^(1/2)` has no value. -/
theorem rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAsWritten_not_holds_complex : ¬rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAsWritten.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAsWritten.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  refine rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample_not_substitution (InterpretationLaws.complexWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) one_ne_zero Complex.I_ne_zero
    (not_powDefined_sqrt_sq_I _) (fun k hk => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAsWritten, List.mem_singleton] at hk
  subst k
  simp [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers]

end OSR.Rubi
