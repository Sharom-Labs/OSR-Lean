module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRule042AndVersion4_16Rule040WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.1.4: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_04Rule042FourLinearPowersUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule042FourLinearPowersUnevaluatedAssumedExpansion.heads
    rubi01_01_01_04Rule042FourLinearPowersUnevaluatedAssumedExpansion .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_assumed_expansion {}

theorem rubi01_01_01_04Rule042FourLinearPowersUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule042FourLinearPowersUnevaluatedAssumedExpansion.heads
    rubi01_01_01_04Rule042FourLinearPowersUnevaluatedAssumedExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_assumed_expansion {}

theorem rubi01_01_01_04Version4_16Rule040FourLinearPowersUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Version4_16Rule040FourLinearPowersUnevaluatedAssumedExpansion.heads
    rubi01_01_01_04Version4_16Rule040FourLinearPowersUnevaluatedAssumedExpansion .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_assumed_expansion {}

theorem rubi01_01_01_04Version4_16Rule040FourLinearPowersUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Version4_16Rule040FourLinearPowersUnevaluatedAssumedExpansion.heads
    rubi01_01_01_04Version4_16Rule040FourLinearPowersUnevaluatedAssumedExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
