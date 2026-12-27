module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules042To058WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRules045To050WithPowersOfLinearAndQuadraticByExpansion

@[expose] public section

/-!
# Rules of section 01.02.01.05 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsForAllExponentsWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_complex :
    rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_complex :
    rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_complex :
    rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_complex :
    rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_complex :
    rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_complex :
    rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
