module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules005To006
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.root_pow K r))) (.app2 _ (.var rfl) (.any_power_of_root_substitution L r (r.evalWithPowers_two_mul_denominator_mul_variable (hc _
    (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_03Rule006TwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.x rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.conditions rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.body rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.result
      rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.integrals rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.any_power_of_root_substitution L r (r.evalWithPowers_two_mul_denominator_mul_variable (hc _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by
    decide))

theorem rubi01_02_03_03Rule006TwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.heads rubi01_02_03_03Rule006TwoBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_03Rule006TwoBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_03Rule006TwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.heads rubi01_02_03_03Rule006TwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_03Rule006TwoBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.heads]) _ rfl)⟩


/-- The written denominator substitution applies to integral orders too. -/
def rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution with
    id := "integration.rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:58"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .rat (.var "n")] }

noncomputable def rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads : List HeadSemantics := rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.heads

private theorem rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.x rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.conditions rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.body rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.result
      rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.integrals rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.root_pow K r))) (.app2 _ (.var rfl) (.any_power_of_root_substitution L r (r.evalWithPowers_two_mul_denominator_mul_variable (hc _
    (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads, rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads, rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads, rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads, rubi01_02_03_03Rule005BinomialPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩


/-- The written denominator substitution applies to integral orders too. -/
def rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_02_03_03Rule006TwoBinomialPowersSubstitution with
    id := "integration.rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:59"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .rat (.var "n")] }

noncomputable def rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator.heads : List HeadSemantics := rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.heads

private theorem rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator.x rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator.conditions rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator.body rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator.result
      rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator.integrals rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.any_power_of_root_substitution L r (r.evalWithPowers_two_mul_denominator_mul_variable (hc _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by
    decide))

theorem rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator.heads, rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator.heads, rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator.heads, rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_03Rule006TwoBinomialPowersSubstitutionWithRationalDenominator.heads, rubi01_02_03_03Rule006TwoBinomialPowersSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
