module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules009To039AndVersion4_16Rules004To007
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
def rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution with
    id := "integration.rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:32"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .rat (.var "m"),
    .int (.var "n"),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.x rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.conditions rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.body rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.result
      rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.integrals rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"d", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 3) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))) (hc _
    (List.mem_of_getElem? (i := 2) rfl)))) (.mul_pow_two_mul_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _
    (List.mem_of_getElem? (i := 3) rfl))) (hc _ (List.mem_of_getElem? (i := 2) rfl)) (hc _
    (List.mem_of_getElem? (i := 0) rfl)))) (.var rfl) (by decide))

theorem rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

theorem rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

/-- The source remains defined at x = 1 with zero outer order. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "q" then 0 else if key = "n2" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution.conditions := by
  norm_num [rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator, rubi01_02_03_02Rule011XPowerTimesTrinomialPowerSubstitution, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨⟨(1 : ℚ), by norm_num⟩, ⟨(1 : ℤ), by norm_num⟩⟩

/-- Keep the conditions of the written root substitution, without its order selectors. -/
def rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution with
    id := "integration.rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:38"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .rat (.var "n")] }

noncomputable def rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.x rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.conditions rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.body rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.result
      rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.integrals rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2
    _ (.var rfl) (.root_pow K r))) (.app2 _ (.var rfl) (.any_power_of_root_substitution L r (r.evalWithPowers_two_mul_denominator_mul_variable (hc _
    (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

theorem rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

/-- The source remains defined at x = 1 with zero outer order. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "q" then 0 else if key = "n2" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution.conditions := by
  norm_num [rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitutionWithRationalDenominator, rubi01_02_03_02Rule030XPowerTimesTrinomialPowerSubstitution, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨(1 : ℚ), by norm_num⟩

end OSR.Rubi
