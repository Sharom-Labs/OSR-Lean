module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules009To039AndVersion4_16Rules004To007
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2
    _ (.var rfl) (.root_pow K r))) (.app2 _ (.var rfl) (.any_power_of_root_substitution L r (r.evalWithPowers_two_mul_denominator_mul_variable (hc _
    (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

end

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"d", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 7) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 4) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl))) (hc _
    (List.mem_of_getElem? (i := 2) rfl)))) (.mul_pow_two_mul_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _
    (List.mem_of_getElem? (i := 7) rfl))) (hc _ (List.mem_of_getElem? (i := 2) rfl)) (hc _
    (List.mem_of_getElem? (i := 0) rfl)))) (.var rfl) (by decide))

theorem rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
