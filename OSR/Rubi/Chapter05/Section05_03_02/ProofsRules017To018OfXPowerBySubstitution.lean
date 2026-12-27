module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules017To018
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

theorem rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.x rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.conditions rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.body rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.result
      rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.integrals rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.root_pow K r))))) (.var rfl) (by decide))

theorem rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.heads rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.heads rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.x rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.conditions rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.body rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.result
      rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.integrals rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.pow (.app2 _ (.var rfl) (.root_pow K r)) (.int _) (by decide))))) (.var rfl)
    (by decide))

theorem rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.heads rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.heads rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
