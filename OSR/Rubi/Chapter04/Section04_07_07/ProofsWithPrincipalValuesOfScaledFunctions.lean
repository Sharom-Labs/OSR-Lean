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

Each theorem follows from the old theorem of the rule (`holdsWithPrincipalValuesWithHeads_of_rotated_functions`).  The old theorem holds for
every reading of a function variable such as `u(x)`, so also for a number times that reading.  The first list names a new parameter for that number.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated_holds_with_principal_values :
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated.HoldsWithPrincipalValuesWithHeads rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated_holds_complex (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected_holds_with_principal_values :
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected.HoldsWithPrincipalValuesWithHeads rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected_holds_complex (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles_holds_with_principal_values :
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles.HoldsWithPrincipalValuesWithHeads rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles_holds_complex (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated_holds_with_principal_values :
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated.HoldsWithPrincipalValuesWithHeads rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated_holds_complex (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected_holds_with_principal_values :
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected.HoldsWithPrincipalValuesWithHeads rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected_holds_complex (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles_holds_with_principal_values :
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles.HoldsWithPrincipalValuesWithHeads rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated_functions [("u", "factor of u")] ["n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles_holds_complex (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_holds_with_principal_values :
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.HoldsWithPrincipalValuesWithHeads rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated_functions [("u", "factor of u")] ["m", "n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_holds_complex (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected_holds_with_principal_values :
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected.HoldsWithPrincipalValuesWithHeads rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated_functions [("u", "factor of u")] ["m", "n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected_holds_complex (by decide) (by decide) (by decide) (.inl rfl)

theorem rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles_holds_with_principal_values :
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles.HoldsWithPrincipalValuesWithHeads rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated_functions [("u", "factor of u")] ["m", "n"]
    [("F", [(["#e"], 1)]), ("factor of u", [(["#i"], 1)])]
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles_holds_complex (by decide) (by decide) (by decide) (.inl rfl)

end OSR.Rubi
