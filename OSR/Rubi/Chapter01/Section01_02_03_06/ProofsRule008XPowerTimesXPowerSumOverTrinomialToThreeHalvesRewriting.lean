module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRules003To008
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.2.3.6: rules with a locally constant factor
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_06Rule008XPowerTimesXPowerSumOverTrinomialToThreeHalvesRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_06Rule008XPowerTimesXPowerSumOverTrinomialToThreeHalvesRewriting.conditions rubi01_02_03_06Rule008XPowerTimesXPowerSumOverTrinomialToThreeHalvesRewriting.body rubi01_02_03_06Rule008XPowerTimesXPowerSumOverTrinomialToThreeHalvesRewriting.result rubi01_02_03_06Rule008XPowerTimesXPowerSumOverTrinomialToThreeHalvesRewriting.integrals :=
  L.reductionHolds_mul_const_pow_div_pow "d" "m" [("n2", .app2 .mul (.int 2) (.var "n")),
      ("q", .app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
      ("r", .app2 .mul (.app2 .mul (.int 3) (.var "n")) (.pow (.int 2) (.int (-1)))),
      ("s", .app2 .mul (.int 2) (.var "n"))] (by decide)
      (.of_multiple L "q" (by decide) fun env hc => ⟨1, by
      have h1 := (hc.conditionHolds_of_mem 5 rfl).2.2
      have h2 := (hc.conditionHolds_of_mem 1 rfl).2.2
      read_values at h1 h2
      rw [h2]
      push_cast
      linear_combination h1 / 2⟩)

theorem rubi01_02_03_06Rule008XPowerTimesXPowerSumOverTrinomialToThreeHalvesRewriting_holds_real : rubi01_02_03_06Rule008XPowerTimesXPowerSumOverTrinomialToThreeHalvesRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_06Rule008XPowerTimesXPowerSumOverTrinomialToThreeHalvesRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_06Rule008XPowerTimesXPowerSumOverTrinomialToThreeHalvesRewriting_holds_complex : rubi01_02_03_06Rule008XPowerTimesXPowerSumOverTrinomialToThreeHalvesRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_06Rule008XPowerTimesXPowerSumOverTrinomialToThreeHalvesRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
