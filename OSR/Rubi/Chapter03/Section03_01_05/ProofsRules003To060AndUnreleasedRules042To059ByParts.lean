module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules003To050AndUnreleasedRules042To057
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules029To060AndUnreleasedRules058To059
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_01_05.ProofsRule050AndUnreleasedRules042To056OfPowerOfLinearInLogOfXPowerAndXPowerByParts
import OSR.Rubi.Chapter03.Section03_01_05.ProofsRules003To049OfXPowerAndPowerOfLinearInLogOfXPowerByParts
import OSR.Rubi.Chapter03.Section03_01_05.ProofsRules059To060AndUnreleasedRules057To059OfPolynomialAndLinearInLogOfXPowerByParts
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
theorem rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads, Heads.isPolynomial])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads, Heads.isPolynomial])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads, Heads.isPolynomial])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads, Heads.isPolynomial])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
