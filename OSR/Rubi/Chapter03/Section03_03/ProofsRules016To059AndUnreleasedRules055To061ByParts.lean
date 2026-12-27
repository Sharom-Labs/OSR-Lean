module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules016To062AndUnreleasedRules055To060
public import OSR.Rubi.Chapter03.Section03_03.StatedRules030To059AndUnreleasedRule061
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_03.ProofsRules016To059AndUnreleasedRules055To060ByParts
import OSR.Rubi.Chapter03.Section03_03.ProofsUnreleasedRule061PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts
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
theorem rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.heads rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03UnreleasedRule061PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule061PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts.heads rubi03_03UnreleasedRule061PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03UnreleasedRule061PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts.heads, Heads.isPolynomial])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03UnreleasedRule061PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts.heads rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.heads rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts.heads rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts.heads, Heads.isPolynomial])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
