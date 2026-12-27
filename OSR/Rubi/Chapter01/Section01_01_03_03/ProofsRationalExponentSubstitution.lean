module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules004To067
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Substitute the denominator root at every rational exponent -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The denominator of an integral exponent is 1; the substitution then becomes the identity. -/
def rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent : CalculusRule := { rubi01_01_03_03Rule004TwoBinomialPowersSubstitution with
  id := "integration.rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:58"
  conditions := [.rat (.var "n")] }

noncomputable def rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent.heads : List HeadSemantics := rubi01_01_03_03Rule004TwoBinomialPowersSubstitution.heads

theorem rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent.x rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent.conditions rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent.body rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent.result
      rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent.integrals rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.root_pow K r))) (.var rfl) (by decide))

theorem rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent.heads rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent.heads, rubi01_01_03_03Rule004TwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent.heads, rubi01_01_03_03Rule004TwoBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent.heads rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent.heads, rubi01_01_03_03Rule004TwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent.heads, rubi01_01_03_03Rule004TwoBinomialPowersSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
