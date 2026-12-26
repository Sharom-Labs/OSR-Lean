module

public import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws
import OSR.Toolkit.BranchCutShapes
public import OSR.Rubi.Chapter01.Section01_04_01.ProofsRules001To026ByRewriting
public import OSR.Rubi.Chapter01.Section01_04_01.ProofsRules034To039OfTwoFunctionPowersByRewriting

@[expose] public section

/-!
# Rules of section 01.04.01 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_with_principal_values :
    rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_holds_with_principal_values :
    rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_holds_of_laws _ _ (PowerDerivativeLaws.turned _ δ)

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_with_principal_values :
    rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_of_laws _ _ (PowerDerivativeLaws.turned _ δ)

theorem rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_holds_with_principal_values :
    rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_holds_with_principal_values :
    rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_holds_with_principal_values :
    rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
