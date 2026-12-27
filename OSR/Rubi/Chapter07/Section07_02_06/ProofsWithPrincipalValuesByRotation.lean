module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules005To013
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter07.Section07_02_06.ProofsRules005To013OfSqrtOfLinearInArccoshOfQuadraticBinomialInClosedFormPart2

@[expose] public section

/-!
# Rules of section 7.2.6 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inr rfl)

theorem rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inr rfl)

theorem rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inr rfl)

theorem rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
