module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRule038WithFunctionsInPlaceOfConstants
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules001To042
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules009To046AndUnreleasedRules045To046
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules021To024
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter04.Section04_07_07.ProofsExponentialForm
import OSR.Rubi.Chapter04.Section04_07_07.ProofsHalfAngles
import OSR.Rubi.Chapter04.Section04_07_07.ProofsRule038WithFunctionsInPlaceOfConstants
import OSR.Rubi.Chapter04.Section04_07_07.ProofsRules017To029OfExp
import OSR.Rubi.Chapter04.Section04_07_07.ProofsRules021To024OfExpInClosedFormPart2
import OSR.Rubi.Chapter04.Section04_07_07.ProofsRules034To035OfPowerOfLinearInCosAndSinPowerByRewriting

@[expose] public section

/-!
# Rules of section 4.7.7 with principal values, for every base of the exponentials

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  A base `F` with the weight `k e` becomes `F ^ exp(-δ k)`, which is off the cut
also for a negative number `F`, and a coefficient `f` in its exponents with the weight `k i` becomes `exp(δ k) f`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_07Rule011ExpTimesTanPowerRewriting_holds_complex :
    rubi04_07_07Rule011ExpTimesTanPowerRewriting.HoldsForAllExponentsWithHeads rubi04_07_07Rule011ExpTimesTanPowerRewriting.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi04_07_07Rule011ExpTimesTanPowerRewriting_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi04_07_07Rule012ExpTimesCotPowerRewriting_holds_complex :
    rubi04_07_07Rule012ExpTimesCotPowerRewriting.HoldsForAllExponentsWithHeads rubi04_07_07Rule012ExpTimesCotPowerRewriting.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi04_07_07Rule012ExpTimesCotPowerRewriting_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate_holds_complex :
    rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate_holds_complex :
    rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi04_07_07Rule027ExpTimesPowerOfLinearInSinRewriting_holds_complex :
    rubi04_07_07Rule027ExpTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi04_07_07Rule027ExpTimesPowerOfLinearInSinRewriting_holds_off_all_cuts (by decide)

theorem rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting_holds_complex :
    rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting_holds_off_all_cuts (by decide)

theorem rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting_holds_complex :
    rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting_holds_off_all_cuts (by decide)

theorem rubi04_07_07Rule033ExpTimesCosPowerTimesPowerOfLinearInSinRewriting_holds_complex :
    rubi04_07_07Rule033ExpTimesCosPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "m", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi04_07_07Rule033ExpTimesCosPowerTimesPowerOfLinearInSinRewriting_holds_off_all_cuts (by decide)

theorem rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting_holds_complex :
    rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "m", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting_holds_off_all_cuts (by decide)

theorem rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting_holds_complex :
    rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "m", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting_holds_off_all_cuts (by decide)

theorem rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables_holds_complex :
    rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables.HoldsForAllExponentsWithHeads rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["n", "u", "u0", "u1"]
    [("F", [(["#e"], 1)]), ("c", [(["#i"], 1)])]
    rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
