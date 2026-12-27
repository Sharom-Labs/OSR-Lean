module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules043To048WithExplicitExpansions
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules046To048 -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesWithScaledFunctions
import OSR.Rubi.Chapter06.Section06_07_07.ProofsRules043To048WithExplicitExpansions
import OSR.Rubi.Chapter06.Section06_07_07.ProofsRules046To048OfExpOfFunctionAndPowerOfSinhOfFunctionInUnevaluated

@[expose] public section

/-!
# Rules of section 6.7.7 with principal values, with weights for function variables

Each theorem follows from the old theorem of the rule (`holdsForAllExponentsWithHeads_of_rotated_functions`).  The old theorem holds for
every reading of a function variable such as `u(x)`, so also for a number times that reading.  The first list names a new parameter for that number.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated_holds_complex :
    rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated.HoldsForAllExponentsWithHeads rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluatedCorrected_holds_complex :
    rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluatedCorrected.HoldsForAllExponentsWithHeads rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluatedCorrected.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluatedCorrected_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated_holds_complex :
    rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated.HoldsForAllExponentsWithHeads rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluatedCorrected_holds_complex :
    rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluatedCorrected.HoldsForAllExponentsWithHeads rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluatedCorrected.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluatedCorrected_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting_holds_complex :
    rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.HoldsForAllExponentsWithHeads rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["m", "n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingCorrected_holds_complex :
    rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingCorrected.HoldsForAllExponentsWithHeads rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingCorrected.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_functions [("u", "factor of u")] ["m", "n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingCorrected_holds_off_all_cuts (by decide) (by decide) (by decide) (.inl rfl)

end OSR.Rubi
