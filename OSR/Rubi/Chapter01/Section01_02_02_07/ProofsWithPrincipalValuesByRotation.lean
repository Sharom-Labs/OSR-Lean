module

public import OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRule012
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules013To016AndUnreleasedRules031To032
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion
import OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRule016RegularLogarithm -- shake: keep (the export finds the counterexample of #16 through this import)
import OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules013To016OfQuadraticBinomialInClosedForm
import OSR.Rubi.Chapter01.Section01_02_02_07.ProofsUnreleasedRules031To032OfQuadraticBinomialInClosedForm

@[expose] public section

/-!
# Rules of section 1.2.2.7 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_complex :
    rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated []
    [("a", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_off_all_cuts (by decide)

theorem rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_complex :
    rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated []
    []
    rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_off_all_cuts (by decide)

theorem rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm_holds_complex :
    rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("A", [([], -4)]), ("a", [([], -2)]), ("b", [([], 2)]), ("c", [([], 6)]), ("d", [([], -4)]), ("x", [([], -2)])]
    rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_complex :
    rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("A", [([], -4)]), ("a", [([], -2)]), ("c", [([], 6)]), ("d", [([], -4)]), ("x", [([], -2)])]
    rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm_holds_complex :
    rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("A", [([], -4)]), ("a", [([], -2)]), ("b", [([], 2)]), ("c", [([], 6)]), ("d", [([], -4)]), ("x", [([], -2)])]
    rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_complex :
    rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("A", [([], -4)]), ("a", [([], -2)]), ("c", [([], 6)]), ("d", [([], -4)]), ("x", [([], -2)])]
    rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm_holds_complex :
    rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.HoldsForAllExponentsWithHeads rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("A", [([], -4)]), ("a", [([], -2)]), ("b", [([], 2)]), ("c", [([], 6)]), ("d", [([], -4)]), ("x", [([], -2)])]
    rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_complex :
    rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("A", [([], -4)]), ("a", [([], -2)]), ("c", [([], 6)]), ("d", [([], -4)]), ("x", [([], -2)])]
    rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
