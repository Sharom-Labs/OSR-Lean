module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
public import OSR.Toolkit.LocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.3.2: rules with a locally constant factor
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting.conditions rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting.body rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting.result rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "c" "m" "k" [] (by decide) (by decide) (.of_succ_div_int L "n" (by decide))

theorem rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting.body rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "c" "m" "k" [] (by decide) (by decide) (.of_succ_div_two_mul_int L "n" (by decide))

theorem rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting.conditions rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting.body rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting.result rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "c" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting.body rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "c" "m" "k" [] (by decide) (by decide) (.of_nint_two L A "n" (by decide))

theorem rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting.conditions rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting.body rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting.result rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "c" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting.body rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "c" "m" "k" [] (by decide) (by decide) (.of_nint_two L A "n" (by decide))

theorem rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

end OSR.Rubi
