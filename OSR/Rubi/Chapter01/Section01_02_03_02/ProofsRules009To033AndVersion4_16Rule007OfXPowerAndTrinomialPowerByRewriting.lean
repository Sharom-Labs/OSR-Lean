module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules009To039AndVersion4_16Rules004To007
public import OSR.Toolkit.LocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.2.3.2: rules with a locally constant factor
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting.body rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting.result
      rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "d" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_succ_div_int L "n" (by decide))

theorem rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting.body rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting.result rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "d" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_succ_div_int L "n" (by decide))

theorem rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting.body rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting.result rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "d" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting.body rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting.result rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "d" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

end OSR.Rubi
