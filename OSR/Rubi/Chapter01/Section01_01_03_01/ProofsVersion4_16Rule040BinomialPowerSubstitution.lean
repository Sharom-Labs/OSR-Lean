module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
public import OSR.Toolkit.ReciprocalSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution.x rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution.conditions rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution.body rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution.result
      rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution.integrals rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd; ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var rfl) (by decide))⟩

theorem rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution .real :=
  rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

end

end OSR.Rubi
