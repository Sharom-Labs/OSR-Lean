module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
public import OSR.Toolkit.LocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.2.3.4: rules with a locally constant factor
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_succ_div_int L "n" (by decide))

theorem rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_succ_div_int L "n" (by decide))

theorem rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result
      rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting.result
      rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

end OSR.Rubi
