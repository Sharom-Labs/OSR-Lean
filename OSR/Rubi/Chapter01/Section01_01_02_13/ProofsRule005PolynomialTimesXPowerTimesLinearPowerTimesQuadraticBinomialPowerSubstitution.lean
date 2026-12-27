module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_13.StatedRule005
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.13: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.x rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.conditions rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.body rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.result
      rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.integrals rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 3) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.mul_left (.fn _ (.cons (.variable_of_scaled_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)))) .nil)) (.root_pow K r)) (.pow
    (.linear_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)))) (.var rfl) (by
    decide))) (.pow (.app2 _ (.var rfl) (.mul_pow_int_literal_of_scaled_root_substitution_exponent_comm K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem?
    (i := 3) rfl))))) (.var rfl) (by decide))

theorem rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
