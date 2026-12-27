module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
public import OSR.Toolkit.ReciprocalSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Reciprocal substitutions for binomial powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

def rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput : CalculusRule := { rubi01_01_03_01Rule036BinomialPowerSubstitution with
  id := "integration.rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:36"
  conditions := [] }

theorem rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput.x rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput.conditions rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput.body rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput.result
      rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput.integrals rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd; ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var rfl) (by decide))⟩

theorem rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput .real :=
  rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

def rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput : CalculusRule := { rubi01_01_03_01Rule050TwoBinomialPowersSubstitution with
  id := "integration.rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:48"
  conditions := [] }

theorem rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput.x rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput.conditions rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput.body rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput.result
      rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput.integrals rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd; ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.app2
    _ (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var rfl) (by decide)) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var rfl) (by decide)))⟩

theorem rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput .real :=
  rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

def rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput : CalculusRule := { rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution with
  id := "integration.rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:40"
  conditions := [] }

theorem rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput.x rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput.conditions rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput.body rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput.result
      rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput.integrals rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd; ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var rfl) (by decide))⟩

theorem rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput .real :=
  rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

end OSR.Rubi
