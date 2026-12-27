module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules007To163AndUnreleasedRules148To161
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules158To159AndUnreleasedRules148To153OfXPowerByParts
import OSR.Rubi.Chapter07.Section07_03_04.ProofsUnreleasedRules158To161OfLinearInLogOfQuadraticBinomialAndXPowerByParts
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# Rules by parts, off the branch cuts over ℂ
-/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
