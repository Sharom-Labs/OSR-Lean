module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules009To064WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 9.3: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluatedAssumedExpansion.heads
    rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluatedAssumedExpansion .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_assumed_expansion {}

theorem rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluatedAssumedExpansion.heads
    rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluatedAssumedExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_assumed_expansion {}

theorem rubi09_03Rule009FunctionUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule009FunctionUnevaluatedAssumedExpansion.heads
    rubi09_03Rule009FunctionUnevaluatedAssumedExpansion .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_assumed_expansion {}

theorem rubi09_03Rule009FunctionUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule009FunctionUnevaluatedAssumedExpansion.heads
    rubi09_03Rule009FunctionUnevaluatedAssumedExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_assumed_expansion {}

theorem rubi09_03Rule047FunctionOverBinomialUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule047FunctionOverBinomialUnevaluatedAssumedExpansion.heads
    rubi09_03Rule047FunctionOverBinomialUnevaluatedAssumedExpansion .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_assumed_expansion {}

theorem rubi09_03Rule047FunctionOverBinomialUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule047FunctionOverBinomialUnevaluatedAssumedExpansion.heads
    rubi09_03Rule047FunctionOverBinomialUnevaluatedAssumedExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_assumed_expansion {}

theorem rubi09_03Rule064FunctionUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule064FunctionUnevaluatedAssumedExpansion.heads
    rubi09_03Rule064FunctionUnevaluatedAssumedExpansion .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_assumed_expansion {}

theorem rubi09_03Rule064FunctionUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule064FunctionUnevaluatedAssumedExpansion.heads
    rubi09_03Rule064FunctionUnevaluatedAssumedExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
