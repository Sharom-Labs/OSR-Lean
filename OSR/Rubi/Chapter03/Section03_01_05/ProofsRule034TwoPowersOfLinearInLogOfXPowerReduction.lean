module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules001To051
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_01_05.ProofsRules015To034
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- 3.1.5 #24 over `ℂ` where `c x^n` and `f x^r` are not on the branch cut of the logarithms. -/
def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionAwayFromBranchCuts : CalculusRule := {rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction with
  id := rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.id ++ "AwayFromBranchCuts"
  conditions := rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0), .ne (.var "f") (.int 0), .ne (.var "r") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n")),
    .app2 .mul (.var "f") (.pow (.var "x") (.var "r"))]}

def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => fun env hc =>
      rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) env fun c h =>
        hc c (List.mem_append_left _ h)

end OSR.Rubi
