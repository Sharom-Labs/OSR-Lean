module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules013To115
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.x rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.conditions rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.body rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.result
      rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.integrals rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"d", "e", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.linear_of_linear_root_substitution_common_denominator K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)))) (.var rfl) (by decide))) (.pow
    (.quadratic_trinomial_of_linear_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)))) (.int _) (by
    decide))

theorem rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.heads rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.heads rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
