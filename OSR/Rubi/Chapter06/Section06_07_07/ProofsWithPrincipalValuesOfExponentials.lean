module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.ProofsRules032To040OfExp
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRule036WithFunctionsInPlaceOfConstants
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040 -- shake: keep
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules021To022
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter06.Section06_07_07.ProofsRule022ExpTimesCschPowerClosedForm
import OSR.Rubi.Chapter06.Section06_07_07.ProofsRule026ExpTimesPowerOfLinearInCoshRewriting
import OSR.Rubi.Chapter06.Section06_07_07.ProofsRule027ExpTimesPowerOfLinearInCoshRewriting
import OSR.Rubi.Chapter06.Section06_07_07.ProofsRule036WithFunctionsInPlaceOfConstants
import OSR.Rubi.Chapter06.Section06_07_07.ProofsRules025To031OfPowerOfLinearInSinhAndExpByRewriting

@[expose] public section

/-!
# Rules of section 6.7.7 with principal values, for every base of the exponentials

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  A base `F` with the weight `k e` becomes `F ^ exp(-δ k)`, which is off the cut
also for a negative number `F`, and a coefficient `f` in its exponents with the weight `k i` becomes `exp(δ k) f`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormNondegenerate_holds_complex :
    rubi06_07_07Rule022ExpTimesCschPowerClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi06_07_07Rule022ExpTimesCschPowerClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi06_07_07Rule022ExpTimesCschPowerClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewriting_holds_complex :
    rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewriting_holds_off_all_cuts (by decide)

theorem rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_complex :
    rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_off_all_cuts (by decide)

theorem rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting_holds_complex :
    rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting_holds_off_all_cuts (by decide)

theorem rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewriting_holds_complex :
    rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "m", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewriting_holds_off_all_cuts (by decide)

theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_complex :
    rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "m", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_off_all_cuts (by decide)

theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate_holds_complex :
    rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "m", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate_holds_off_all_cuts (by decide)

theorem rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_complex :
    rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "m", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_off_all_cuts (by decide)

theorem rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables_holds_complex :
    rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables.HoldsForAllExponentsWithHeads rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["n", "u", "u0", "u1"]
    [("F", [(["#e"], 1)]), ("c", [(["#i"], 1)])]
    rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
