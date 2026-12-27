module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_04.StatedVersion4_16Rules019To020
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter09.Section09_04.ProofsVersion4_16Rules019To020OfBinomialInFunctionByRewriting

@[expose] public section

/-!
# Rules of section 9.4 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting_holds_complex :
    rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting.HoldsForAllExponentsWithHeads rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["n"]
    []
    rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting_holds_complex :
    rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting.HoldsForAllExponentsWithHeads rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["n"]
    []
    rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
