module

public import OSR.Rubi.Chapter05.Section05_03_03.StatedRules003To016
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.x rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.conditions rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.body rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.result
      rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.integrals rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.app1 _ (.app2 _ (.var rfl) (.root_pow K r)))))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.variable_of_root_substitution K r))) (.int _) (by decide))

theorem rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.x rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.conditions rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.body rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.result
      rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.integrals rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.app1 _ (.pow (.app2 _ (.var rfl) (.root_pow K r)) (.int _) (by decide)))))) (.pow (.app2 _
    (.var rfl) (.app2 _ (.var rfl) (.variable_of_root_substitution K r))) (.int _) (by decide))

theorem rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
