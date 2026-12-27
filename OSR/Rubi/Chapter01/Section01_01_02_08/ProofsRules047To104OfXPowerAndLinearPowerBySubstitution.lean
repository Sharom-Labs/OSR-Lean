module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules004To104
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.x rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.conditions rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.body rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.result
      rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.integrals rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.linear_of_scaled_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl)))) (.var rfl) (by decide))) (.pow
    (.app2 _ (.var rfl) (.mul_pow_int_literal_of_scaled_root_substitution_exponent_comm K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4)
    rfl))))) (.var rfl) (by decide))

theorem rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads]) _ rfl)⟩

end

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.x rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.conditions rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.body rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.result
      rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.integrals rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"c", "d", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_left_swapped (.pow (.variable_of_linear_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _
    (List.mem_of_getElem? (i := 6) rfl)))) (.var rfl) (by decide)) (.root_pow K r)) (.pow (.quadratic_binomial_of_linear_root_substitution
    K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl)))) (.var rfl) (by decide))

theorem rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
