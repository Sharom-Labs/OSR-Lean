module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_08.ProofsRules001To014InClosedForm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.OffCutWeights

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.8: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- 4.7.8 #1 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts : CalculusRule := {rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm with
  id := rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.id ++ "AwayFromBranchCuts"
  conditions := rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => ReductionHoldsForAllExponents.antiderivativeHolds_of_reduction_without_integrals
      (rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)) fun _ h => List.mem_append_left _ h

/-- 4.7.8 #2 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts : CalculusRule := {rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm with
  id := rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.id ++ "AwayFromBranchCuts"
  conditions := rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => ReductionHoldsForAllExponents.antiderivativeHolds_of_reduction_without_integrals
      (rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)) fun _ h => List.mem_append_left _ h

/-- 4.7.8 #3 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts : CalculusRule := {rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction with
  id := rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.id ++ "AwayFromBranchCuts"
  conditions := rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => fun env hc =>
      rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) env fun c h =>
        hc c (List.mem_append_left _ h)

/-- 4.7.8 #4 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts : CalculusRule := {rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction with
  id := rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.id ++ "AwayFromBranchCuts"
  conditions := rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => fun env hc =>
      rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) env fun c h =>
        hc c (List.mem_append_left _ h)

end OSR.Rubi
