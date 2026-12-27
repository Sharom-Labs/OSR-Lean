module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules001To022
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.x rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.conditions rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.body rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.result
      rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.integrals rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 4) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.any_power_of_root_substitution L r r.evalWithPowers_denominator_mul_variable))))) (.var rfl) (by decide))

theorem rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.heads rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.heads rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.x rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.conditions rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.body rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.result
      rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.integrals rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 4) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.pow (.app2 _ (.var rfl) (.any_power_of_root_substitution L r r.evalWithPowers_denominator_mul_variable)) (.int _) (by decide))))) (.var
    rfl) (by decide))

theorem rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.heads rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.heads rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
