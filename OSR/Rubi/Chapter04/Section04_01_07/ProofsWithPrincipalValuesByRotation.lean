module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRule044AndVersion4_16Rule018
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter04.Section04_01_07.ProofsRule044AndVersion4_16Rule018OfBinomialInSinByRewriting

@[expose] public section

/-!
# Rules of section 4.1.7 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_07Rule044OneOverBinomialInSinRewriting_holds_complex :
    rubi04_01_07Rule044OneOverBinomialInSinRewriting.HoldsForAllExponentsWithHeads rubi04_01_07Rule044OneOverBinomialInSinRewriting.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["n"]
    []
    rubi04_01_07Rule044OneOverBinomialInSinRewriting_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewriting_holds_complex :
    rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewriting.HoldsForAllExponentsWithHeads rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewriting.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["n"]
    []
    rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewriting_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
