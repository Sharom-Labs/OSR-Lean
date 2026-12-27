module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules028To067
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Weaker conditions for Rules028To037 -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower

def rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution : CalculusRule := { rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution with
  id := "integration.rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:52"
  conditions := [.rat (.var "m"),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution.heads : List HeadSemantics := rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads

theorem rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution.x rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution.conditions rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution.body rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution.result
      rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution.integrals rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl)
    (.mul_pow_int_literal_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))))) (.var rfl) (by
    decide))) (.pow (.app2 _ (.var rfl) (.mul_pow_int_literal_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem?
    (i := 1) rfl))))) (.var rfl) (by decide))

theorem rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution.heads rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution.heads, rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution.heads, rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution.heads rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution.heads, rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution.heads, rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
