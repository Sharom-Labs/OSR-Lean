module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules003To036
public import OSR.Toolkit.LocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.3.6: rules with a locally constant factor
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting.conditions rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting.body rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting.result rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "g" "m" "k" [] (by decide) (by decide) (.of_succ_div_int L "n" (by decide))

theorem rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting.heads rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting.heads rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting.conditions rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting.body rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting.result rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "g" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting.heads rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting.heads rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

end OSR.Rubi
