module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.ProofsFresnelWithDefinedScales
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-!
# Rules of section 5.1.6 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_complex :
    rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.HoldsForAllExponentsWithHeads rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], -2)]), ("b", [([], -2)])]
    rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_off_all_cuts (by decide) (.inl (by decide)) (.inr rfl)

theorem rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot_holds_complex :
    rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot.HoldsForAllExponentsWithHeads rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot_holds_off_all_cuts (by decide) (.inl (by decide)) (.inr rfl)

theorem rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_complex :
    rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.HoldsForAllExponentsWithHeads rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], -2)]), ("b", [([], -2)])]
    rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_off_all_cuts (by decide) (.inl (by decide)) (.inr rfl)

end OSR.Rubi
