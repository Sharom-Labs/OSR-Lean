module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRule045AndUnreleasedRule129
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedUnreleasedRule130AndVersion4_16Rule125
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRule045AndUnreleasedRule129
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsUnreleasedRule130AndVersion4_16Rule125

@[expose] public section

/-!
# Rules of section 01.02.01.02 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsWithPrincipalValuesWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients_holds_with_principal_values :
    rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun δ h0 h1 => rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
