module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRule017AndVersion4_16Rule006
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.x rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.conditions rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.body rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.result
      rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.integrals rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"d", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.app2 _ (.var rfl)
    (.mul_pow_int_literal_of_scaled_root_substitution_exponent_comm K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))))) (.mul_pow_int_literal_of_scaled_root_substitution_exponent_comm K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))))) (.var rfl) (by decide))

theorem rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.heads rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.heads rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
