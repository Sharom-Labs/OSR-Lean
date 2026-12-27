module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules003To066
public import OSR.Toolkit.LocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 6.1.12: rules with a locally constant factor
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.conditions rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.body rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.result rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (.of_succ_div_int L "n" (by decide))

theorem rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.conditions rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.body rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.result rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (.of_succ_div_int L "n" (by decide))

theorem rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.conditions rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.body rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.result rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.conditions rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.body rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.result rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.conditions rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.body rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.result rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.conditions rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.body rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.result rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

end OSR.Rubi
