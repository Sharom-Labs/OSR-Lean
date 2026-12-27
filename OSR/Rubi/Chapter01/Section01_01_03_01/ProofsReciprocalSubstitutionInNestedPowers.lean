module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
public import OSR.Toolkit.ReciprocalSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Reciprocal substitution inside a nested binomial power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput : CalculusRule := { rubi01_01_03_01Rule056BinomialPowerSubstitution with
  id := "integration.rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:56"
  conditions := [] }

theorem rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput.x rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput.conditions rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput.body
      rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput.result rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput.integrals rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl) fun _ _ _ hd =>
    have hv := K.ne_zero_of_variable_pow_occurs "q" (by decide) hd
    ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.pow
      (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow
        (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R)) (.var rfl) (by decide))))
      (.var rfl) (by decide))⟩

theorem rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput_holds_real : rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput.HoldsForAllExponents .real :=
  rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput_holds_of_laws PowerDerivativeLaws.real PowersOfReciprocalsLaw.real

theorem rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput_holds_complex : rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput_holds_of_laws PowerDerivativeLaws.complex PowersOfReciprocalsLaw.complex

def rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput : CalculusRule := { rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitution with
  id := "integration.rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:52"
  conditions := [] }

theorem rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput.x rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput.conditions rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput.body
      rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput.result rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput.integrals rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl) fun _ _ _ hd =>
    have hv := K.ne_zero_of_variable_pow_occurs "q" (by decide) hd
    ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.pow
      (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow
        (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R)) (.var rfl) (by decide))))
      (.var rfl) (by decide))⟩

theorem rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput_holds_real : rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput.HoldsForAllExponents .real :=
  rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput_holds_of_laws PowerDerivativeLaws.real PowersOfReciprocalsLaw.real

theorem rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput_holds_complex : rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput_holds_of_laws PowerDerivativeLaws.complex PowersOfReciprocalsLaw.complex


end OSR.Rubi
