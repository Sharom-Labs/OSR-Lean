module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules007To157OfXPowerByParts
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules158To159AndUnreleasedRules148To153OfXPowerByParts
import OSR.Rubi.Chapter05.Section05_03_04.ProofsUnreleasedRules158To161OfLinearInLogOfQuadraticBinomialAndXPowerByParts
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
theorem rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByParts.heads rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByParts.heads rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByParts.heads rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByParts.heads rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.heads rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.heads rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.heads rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.heads rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.heads rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.heads rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.heads rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.heads rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts.heads rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts.heads rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts.heads rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts.heads rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
