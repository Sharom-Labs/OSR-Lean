module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules045To050WithExplicitExpansions
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules048To050 -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesWithScaledFunctions
import OSR.Rubi.Chapter04.Section04_07_07.ProofsRules038To050OfExpByRewriting
import OSR.Rubi.Chapter04.Section04_07_07.ProofsRules045To050WithExplicitExpansions
import OSR.Rubi.Chapter04.Section04_07_07.ProofsRules048To049OfExpOfFunctionInUnevaluated

@[expose] public section

/-!
# Rules of section 4.7.7 with principal values, with weights for function variables

Each theorem follows from the old theorem of the rule (`holdsForAllExponentsWithHeads_of_rotated_functions`).  The old theorem holds for
every reading of a function variable such as `u(x)`, so also for a number times that reading.  The first list names a new parameter for that number.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated_holds_complex :
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated.HoldsForAllExponentsWithHeads rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected_holds_complex :
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected.HoldsForAllExponentsWithHeads rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles_holds_complex :
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles.HoldsForAllExponentsWithHeads rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated_holds_complex :
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated.HoldsForAllExponentsWithHeads rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected_holds_complex :
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected.HoldsForAllExponentsWithHeads rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles_holds_complex :
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles.HoldsForAllExponentsWithHeads rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_holds_complex :
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.HoldsForAllExponentsWithHeads rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["m", "n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected_holds_complex :
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected.HoldsForAllExponentsWithHeads rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["m", "n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles_holds_complex :
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles.HoldsForAllExponentsWithHeads rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["m", "n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

end OSR.Rubi
