module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules099To100OfTwoCotsAndOfLinearInCosAndSinOfFunction
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules032To079WithSinOrCosOfFunctionOrReciprocal
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter04.Section04_07_09.ProofsLinearRewrites
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules053To075ByRewriting

@[expose] public section

/-!
# Rules of section 04.07.09 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsForAllExponentsWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting_holds_complex :
    rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting_holds_of_laws _ _ (PowerDerivativeLaws.turned _ δ) (InterpretationLaws.turned_of_pos _ h0 h1).fn (InterpretationLaws.turned_of_pos _ h0 h1).alg

theorem rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting_holds_complex :
    rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting_holds_of_laws _ _ (PowerDerivativeLaws.turned _ δ) (InterpretationLaws.turned_of_pos _ h0 h1).fn (InterpretationLaws.turned_of_pos _ h0 h1).alg

theorem rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting_holds_complex :
    rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting_holds_complex :
    rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate_holds_complex :
    rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate_holds_of_laws _ _ (PowerDerivativeLaws.turned _ δ) Section04_07_09.isotropic_cos_add_sin_eq_exp_complex

end OSR.Rubi
