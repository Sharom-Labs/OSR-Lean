module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.ProofsRule059OneOverQuadraticBinomialInFunctionExpansion
public import OSR.Rubi.Chapter09.Section09_03.StatedRule059WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.ArbitraryFunctions
public import OSR.Toolkit.WithoutHeads
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 9.3: functions of `x` in place of constants

Most of these rules follow from the theorem for constants (`OSR.Toolkit.ArbitraryFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables.heads rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables
    .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_rule (us := ["v"]) (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficients_holds_real.off_all_cuts_real)

theorem rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads
    rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables.heads rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables
    .complex :=
  holdsOffAllCutsWithHeads_complex_of_constant_rule (us := ["v"]) (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficients_holds_off_all_cuts)

end OSR.Rubi
