module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
public import OSR.Toolkit.LocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.3.4: rules with a locally constant factor
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting.body rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (.of_succ_div_int L "n" (by decide))

theorem rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting.body rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting.body rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

end OSR.Rubi
