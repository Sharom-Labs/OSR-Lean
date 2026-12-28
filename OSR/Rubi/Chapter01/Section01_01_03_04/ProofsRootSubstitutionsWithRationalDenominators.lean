module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RootSubstitution

@[expose] public section

/-! # Root substitutions at any admissible denominator -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Keep the conditions of the written root substitution, without its order selectors. -/
def rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution with
    id := "integration.rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:77"
    conditions := [.rat (.var "m"),
    .int (.var "n"),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.x rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.conditions rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.body rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.result
      rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.integrals rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 2) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) (hc _
    (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) (hc _
    (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))

theorem rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

theorem rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

/-- The source remains defined at x = 1 with zero outer order. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "q" then 0 else if key = "n2" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution.conditions := by
  norm_num [rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator, rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨⟨(1 : ℚ), by norm_num⟩, ⟨(1 : ℤ), by norm_num⟩⟩

/-- Keep the conditions of the written root substitution, without its order selectors. -/
def rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution with
    id := "integration.rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:88"
    conditions := [.rat (.var "n")] }

noncomputable def rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.x rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.conditions rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.body rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.result
      rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.integrals rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2
    _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

theorem rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

/-- The source remains defined at x = 1 with zero outer order. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "q" then 0 else if key = "n2" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution.conditions := by
  norm_num [rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator, rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨(1 : ℚ), by norm_num⟩

end OSR.Rubi
