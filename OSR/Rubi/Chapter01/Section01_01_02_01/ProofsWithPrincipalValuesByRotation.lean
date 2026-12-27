module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.ProofsReciprocalQuadraticWithDefinedRoots
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRules006To024
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRules006To024InClosedForm

@[expose] public section

/-!
# Rules of section 1.1.2.1 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm_holds_complex :
    rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("b", [([], 8)]), ("x", [([], -4)])]
    rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_complex :
    rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_complex :
    rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 4)]), ("x", [([], 2)])]
    rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_complex :
    rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_complex :
    rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_complex :
    rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 4)]), ("x", [([], 2)])]
    rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm_holds_complex :
    rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("b", [([], 8)]), ("x", [([], -4)])]
    rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_complex :
    rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("b", [([], 8)]), ("x", [([], -4)])]
    rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_complex :
    rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("b", [([], 8)]), ("x", [([], -4)])]
    rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
