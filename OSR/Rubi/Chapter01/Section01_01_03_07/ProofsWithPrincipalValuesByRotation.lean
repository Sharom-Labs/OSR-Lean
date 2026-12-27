module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules002To048
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules011To052
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_01_03_07.ProofsPolynomialCoefficientsRules014To016OfPolynomialAndCubicBinomial
import OSR.Rubi.Chapter01.Section01_01_03_07.ProofsPolynomialCoefficientsRules017To019OfPolynomialAndCubicBinomialByExpansion
import OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules034To051

@[expose] public section

/-!
# Rules of section 1.1.3.7 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion_holds_complex :
    rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 3)]), ("b", [([], 3)])]
    rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion_holds_complex :
    rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 3)]), ("b", [([], 3)])]
    rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion_holds_complex :
    rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 3)]), ("b", [([], 3)])]
    rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion_holds_complex :
    rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 3)]), ("b", [([], 3)])]
    rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion_holds_complex :
    rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated []
    [("a", [([], -36)]), ("c", [([], -24)]), ("x", [([], -6)])]
    rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion_holds_off_all_cuts (by decide)

end OSR.Rubi
