module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03.StatedRules015To016
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.x rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.conditions rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.body rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.result
      rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.integrals rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.app1 _ (.app2 _ (.var rfl) (.root_pow K r)))))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.variable_of_root_substitution K r))) (.int _) (by decide))

theorem rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.heads rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.heads rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.x rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.conditions rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.body rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.result
      rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.integrals rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.app1 _ (.pow (.app2 _ (.var rfl) (.root_pow K r)) (.int _) (by decide)))))) (.pow (.app2 _
    (.var rfl) (.app2 _ (.var rfl) (.variable_of_root_substitution K r))) (.int _) (by decide))

theorem rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.heads rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.heads rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
