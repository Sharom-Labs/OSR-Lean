module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_01.StatedRule002
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_01Rule002TrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_01Rule002TrinomialPowerSubstitution.x rubi01_02_03_01Rule002TrinomialPowerSubstitution.conditions rubi01_02_03_01Rule002TrinomialPowerSubstitution.body rubi01_02_03_01Rule002TrinomialPowerSubstitution.result
      rubi01_02_03_01Rule002TrinomialPowerSubstitution.integrals rubi01_02_03_01Rule002TrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.root_pow K r))) (.app2 _ (.var rfl) (.any_power_of_root_substitution L r (r.evalWithPowers_two_mul_denominator_mul_variable (hc _ (List.mem_of_getElem?
    (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_01Rule002TrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_01Rule002TrinomialPowerSubstitution.heads rubi01_02_03_01Rule002TrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_01Rule002TrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_01Rule002TrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_01Rule002TrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_01Rule002TrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_01Rule002TrinomialPowerSubstitution.heads rubi01_02_03_01Rule002TrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_01Rule002TrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_01Rule002TrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_01Rule002TrinomialPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
