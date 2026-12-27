module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules012To113
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution.x rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution.conditions rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution.body rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution.result
      rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution.integrals rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"d", "e", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.linear_of_linear_root_substitution_common_denominator K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)))) (.var rfl) (by decide))) (.pow
    (.quadratic_binomial_of_linear_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)))) (.int _) (by decide))

theorem rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution.heads rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution.heads rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
