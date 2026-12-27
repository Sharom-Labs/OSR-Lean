module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules010To053
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.x rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.conditions rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.body rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.result
      rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.integrals rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"c", "d", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.fn _ (.cons (.variable_of_linear_root_substitution_root_first K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl)))) .nil)) (.var rfl) (by decide)))
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.base_pow_of_root_substitution K r))) (.var rfl) (by decide))

theorem rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.heads rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.heads rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
