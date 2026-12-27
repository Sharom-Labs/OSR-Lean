module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules013To022
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.x rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.conditions rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.body rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.result
      rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.integrals rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 4) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.any_power_of_root_substitution L r r.evalWithPowers_denominator_mul_variable))))) (.var rfl) (by decide))

theorem rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.x rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.conditions rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.body rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.result
      rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.integrals rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 4) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.pow (.app2 _ (.var rfl) (.any_power_of_root_substitution L r r.evalWithPowers_denominator_mul_variable)) (.int _) (by decide))))) (.var
    rfl) (by decide))

theorem rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.x rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.conditions rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.body rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.result
      rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.integrals rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.root_pow K r))))) (.var rfl) (by decide))

theorem rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.x rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.conditions rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.body rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.result
      rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.integrals rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.pow (.app2 _ (.var rfl) (.root_pow K r)) (.int _) (by decide))))) (.var rfl)
    (by decide))

theorem rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
