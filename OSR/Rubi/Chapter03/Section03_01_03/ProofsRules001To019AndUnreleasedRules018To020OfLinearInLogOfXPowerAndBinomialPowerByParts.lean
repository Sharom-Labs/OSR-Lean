module

public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules001To020AndUnreleasedRules018To020
import OSR.Rubi.Chapter03.Section03_01_03.ProofsRules001To019AndUnreleasedRules018To020OfLinearInLogOfXPowerAndBinomialPowerByPartsPart2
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
theorem rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts .complex :=
  holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts .complex :=
  holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts.heads rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts .complex :=
  holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts .complex :=
  holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts .complex :=
  holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
