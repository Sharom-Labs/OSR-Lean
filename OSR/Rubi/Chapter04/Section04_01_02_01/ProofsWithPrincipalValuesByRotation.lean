module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsSineEllipticPiWithNormalizedRadicands
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules073To081 -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules076To081OfSqrtOfLinearInSinAndSqrtSinInClosedForm

@[expose] public section

/-!
# Rules of section 4.1.2.1 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands_holds_complex :
    rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("b", [([], -2)])]
    rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm_holds_complex :
    rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("b", [([], -2)])]
    rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm_holds_complex :
    rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
