module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules003To036
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.x rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.conditions rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.body rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.result
      rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.integrals rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"g", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var
    rfl) (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) (hc _
    (List.mem_of_getElem? (i := 0) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) (hc _
    (List.mem_of_getElem? (i := 0) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) (hc _
    (List.mem_of_getElem? (i := 0) rfl)))) (.var rfl) (by decide))

theorem rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.heads rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.heads rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.x rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.conditions rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.body rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.result
      rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.integrals rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _
    (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.heads rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.heads rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
