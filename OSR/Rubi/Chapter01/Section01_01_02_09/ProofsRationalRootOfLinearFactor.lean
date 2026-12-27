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

/-! # Substitution by a denominator root of a linear factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

def rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope : CalculusRule := { rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution with
  id := "integration.rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:100"
  conditions := [.rat (.var "m"), .ne (.var "e") (.int 0)] }

noncomputable def rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope.heads : List HeadSemantics := [Heads.denominator]

theorem rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope.x rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope.conditions rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope.body rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope.result
      rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope.integrals rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"d", "e", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.linear_of_linear_root_substitution_common_denominator K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))) (.pow
    (.quadratic_binomial_of_linear_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.int _) (by decide))

theorem rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope.heads rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope.heads, Heads.denominator], fun E hE => rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope.heads]) _ rfl)⟩

theorem rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope.heads rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope.heads, Heads.denominator], fun E hE => rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope.heads]) _ rfl)⟩

end OSR.Rubi
