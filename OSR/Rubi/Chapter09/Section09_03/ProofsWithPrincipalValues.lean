module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRule059
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter09.Section09_03.ProofsRule059OneOverQuadraticBinomialInFunctionExpansion

@[expose] public section

/-!
# Rules of section 09.03 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficients_holds_with_principal_values :
    rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
