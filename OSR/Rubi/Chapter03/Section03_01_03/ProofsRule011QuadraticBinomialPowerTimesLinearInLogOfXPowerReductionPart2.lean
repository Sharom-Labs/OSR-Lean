module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_01_03.ProofsRule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- 3.1.3 #8 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAwayFromBranchCuts : CalculusRule := {rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction with
  id := rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.id ++ "AwayFromBranchCuts"
  conditions := rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAwayFromBranchCuts.heads rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => fun env hc =>
      rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) env fun c h =>
        hc c (List.mem_append_left _ h)

end OSR.Rubi
