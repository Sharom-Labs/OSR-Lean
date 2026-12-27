module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRules002To006OfFunctionByRewriting
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To038WithFunctionFactor
public import OSR.Toolkit.WithoutHeads
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_01.ProofsAbsoluteValues
import OSR.Rubi.Chapter01.Section01_01_01_01.ProofsLocallyConstantFactor
import OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRules009To013OfFunctionByRewriting
import OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRules015To037AndVersion4_16Rule001
import OSR.Toolkit.ArbitraryFactor

@[expose] public section

/-!
# Rubi section 1.1.1.1: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor.heads
    rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor.heads
    rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_off_all_cuts)

theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewritingFunctionFactor.heads
    rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewritingFunctionFactor.heads
    rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_off_all_cuts)

theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewritingFunctionFactor.heads
    rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewritingFunctionFactor.heads
    rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts)

theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewritingFunctionFactor.heads
    rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewritingFunctionFactor.heads
    rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts)

theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewritingFunctionFactor.heads
    rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewritingFunctionFactor.heads
    rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts)

theorem rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingFunctionFactor.heads
    rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingFunctionFactor.heads
    rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_holds_off_all_cuts)

theorem rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts)

theorem rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts)

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts)

theorem rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingCorrectedFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingCorrectedFunctionFactor.heads rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingCorrectedFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingCorrected_holds_real.off_all_cuts_real)

theorem rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactor.heads
    rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting_holds_off_all_cuts

theorem rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingCorrectedFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingCorrectedFunctionFactor.heads rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingCorrectedFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingCorrected_holds_real.off_all_cuts_real)

theorem rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactor.heads
    rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting_holds_off_all_cuts

theorem rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedFunctionFactor.heads rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrected_holds_real.off_all_cuts_real)

theorem rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCutsFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCutsFunctionFactor.heads rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCutsFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts_holds_off_all_cuts

theorem rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingCorrectedFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingCorrectedFunctionFactor.heads rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingCorrectedFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingCorrected_holds_real.off_all_cuts_real)

theorem rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactor.heads
    rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting_holds_off_all_cuts

end OSR.Rubi
