module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRules080To096
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter06.Section06_07_09.ProofsRules092To096ByExpansion

@[expose] public section

/-!
# Rules of section 06.07.09 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate_holds_with_principal_values :
    rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
