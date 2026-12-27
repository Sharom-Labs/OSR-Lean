module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_01.StatedRules003To008
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution.x rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution.conditions rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution.body rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution.result
      rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution.integrals rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.root_pow K r))))) (.var rfl) (by decide))

theorem rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution.heads rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution.heads rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution.x rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution.conditions rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution.body rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution.result
      rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution.integrals rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.pow (.app2 _ (.var rfl) (.root_pow K r)) (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution.heads rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution.heads rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
