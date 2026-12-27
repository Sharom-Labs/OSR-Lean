module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_01.StatedRules007To008
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.x rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.conditions rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.body rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.result
      rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.integrals rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.root_pow K r))))) (.var rfl) (by decide))

theorem rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.heads rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.heads rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.x rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.conditions rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.body rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.result
      rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.integrals rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.pow (.app2 _ (.var rfl) (.root_pow K r)) (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.heads rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.heads rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
