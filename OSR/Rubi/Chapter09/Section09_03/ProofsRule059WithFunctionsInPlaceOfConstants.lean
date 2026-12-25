module

public import OSR.Rubi.Chapter09.Section09_03.ProofsRule059OneOverQuadraticBinomialInFunctionExpansion
public import OSR.Rubi.Chapter09.Section09_03.StatedRule059WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.ArbitraryFunctions
public import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 9.3: functions of `x` in place of constants

Most of these rules follow from the theorem for constants (`OSR.Toolkit.ArbitraryFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables.heads rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables
    .real :=
  holdsForAllExponentsWithHeads_real_of_constant_rule (us := ["v"]) (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficients_holds_real)

theorem rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables.heads rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables
    .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_rule (us := ["v"]) (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficients_holds_complex)

end OSR.Rubi
