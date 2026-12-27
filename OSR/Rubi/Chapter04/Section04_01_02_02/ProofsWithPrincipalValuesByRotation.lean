module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules075To077WithPowersOfCosAndSinAndLinearInSinBySubstitution
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 4.1.2.2 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot_holds_complex :
    rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot_holds_off_all_cuts (by decide)

end OSR.Rubi
