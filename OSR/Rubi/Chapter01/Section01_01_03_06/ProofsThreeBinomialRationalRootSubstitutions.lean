module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules003To036
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Denominator-root substitutions through three binomial powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Retain only the orders and scale needed by the written root substitution. -/
def rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution with
    id := "integration.rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:38"
    conditions := [.rat (.var "m"),
    .int (.var "n"),
    .ne (.var "g") (.int 0)] }

noncomputable def rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.heads : List HeadSemantics := rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.heads

private theorem rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.x rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.conditions rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.body rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.result
      rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.integrals rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"g", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 2) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var
    rfl) (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) (hc _
    (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) (hc _
    (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) (hc _
    (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))

theorem rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.heads, rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.heads, rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.heads, rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.heads, rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution.heads]) _ rfl)⟩

/-- Retain only the orders and scale needed by the written root substitution. -/
def rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution with
    id := "integration.rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:40"
    conditions := [.rat (.var "n")] }

noncomputable def rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.heads : List HeadSemantics := rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.heads

private theorem rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.x rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.conditions rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.body rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.result
      rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.integrals rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _
    (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.heads, rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.heads, rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.heads, rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.heads, rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution.heads]) _ rfl)⟩

/-- At unit parameters the order-one root is the identity and the source is defined. -/
example :
    let env : String → ℝ := fun _ => 1
    AllConditionsHold .real .real env rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.body := by
  norm_num [rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator,
    rubi01_01_03_06Rule010XPowerTimesThreeBinomialPowersSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  exact ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩

/-- At unit parameters the order-one root is the identity and the source is defined. -/
example :
    let env : String → ℝ := fun _ => 1
    AllConditionsHold .real .real env rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator.body := by
  norm_num [rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitutionWithRationalDenominator,
    rubi01_01_03_06Rule024XPowerTimesThreeBinomialPowersSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
