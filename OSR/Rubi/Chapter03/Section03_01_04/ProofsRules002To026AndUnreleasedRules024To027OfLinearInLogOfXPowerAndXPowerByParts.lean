module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules002To029AndUnreleasedRules024To027
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRules002To026AndUnreleasedRules024To026OfLinearInLogOfXPowerAndXPowerByParts
import OSR.Rubi.Chapter03.Section03_01_04.ProofsUnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts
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
theorem rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
