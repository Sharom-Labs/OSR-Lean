module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RootLeaves

@[expose] public section

/-! # Root substitutions at any admissible denominator -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Keep the conditions of the written root substitution, without its order selectors. -/
def rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution with
    id := "integration.rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:107"
    conditions := [.rat (.var "m"),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.x rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.conditions rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.body rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.result
      rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.integrals rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"f", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 3) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))) (hc _
    (List.mem_of_getElem? (i := 2) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var
    rfl) (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))) (hc _
    (List.mem_of_getElem? (i := 2) rfl)))) (.mul_pow_two_mul_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _
    (List.mem_of_getElem? (i := 3) rfl))) (hc _ (List.mem_of_getElem? (i := 2) rfl)) (hc _
    (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))

theorem rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

/-- The source remains defined at x = 1 with zero outer order. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "q" then 0 else if key = "n2" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.conditions := by
  norm_num [rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator, rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨⟨(1 : ℚ), by norm_num⟩, ⟨(1 : ℤ), by norm_num⟩⟩

/-- Keep the conditions of the written root substitution, without its order selectors. -/
def rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution with
    id := "integration.rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:117"
    conditions := [.rat (.var "n"),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

noncomputable def rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.x rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.conditions rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.body rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.result
      rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.integrals rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.app2 _ (.var rfl) (.any_power_of_root_substitution L r (r.evalWithPowers_two_mul_denominator_mul_variable (hc
    _ (List.mem_of_getElem? (i := 1) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

/-- The source remains defined at x = 1 with zero outer order. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "q" then 0 else if key = "n2" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.conditions := by
  norm_num [rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionWithRationalDenominator, rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨(1 : ℚ), by norm_num⟩

/-- Keep the conditions of the written root substitution, without its order selectors. -/
def rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution with
    id := "integration.rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:118"
    conditions := [.rat (.var "n"),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

noncomputable def rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.x rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.conditions rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.body rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.result
      rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.integrals rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2
    _ (.var rfl) (.any_power_of_root_substitution L r (r.evalWithPowers_two_mul_denominator_mul_variable (hc _ (List.mem_of_getElem? (i := 1) rfl)))))) (.var
    rfl) (by decide))

theorem rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

/-- The source remains defined at x = 1 with zero outer order. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "q" then 0 else if key = "n2" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution.conditions := by
  norm_num [rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator, rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨(1 : ℚ), by norm_num⟩

end OSR.Rubi
