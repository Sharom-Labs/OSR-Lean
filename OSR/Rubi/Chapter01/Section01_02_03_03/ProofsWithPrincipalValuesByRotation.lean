module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsHalfPowerExpansionsOffCut
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules016To017OfBinomial
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules018To022OfBinomialByExpansion
import OSR.Toolkit.BranchCutShapes

@[expose] public section

/-!
# Rules of section 1.2.3.3 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_03Rule017BinomialOverBinomialExpansion_holds_with_principal_values :
    rubi01_02_03_03Rule017BinomialOverBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_02_03_03Rule017BinomialOverBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n", "n2"]
    [("d", [([], 2)]), ("e", [([], 2)])]
    rubi01_02_03_03Rule017BinomialOverBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut_holds_with_principal_values :
    rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut.HoldsWithPrincipalValuesWithHeads rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n", "n2"]
    [("d", [([], 2)]), ("e", [([], 2)])]
    rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut_holds_complex (by decide) (.inr fun _ => branchCutsAreThin_of_moves (by decide)) (.inl rfl)

theorem rubi01_02_03_03Rule018BinomialOverBinomialExpansion_holds_with_principal_values :
    rubi01_02_03_03Rule018BinomialOverBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_02_03_03Rule018BinomialOverBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["n", "n2"]
    [("d", [([], 2)]), ("e", [([], 2)])]
    rubi01_02_03_03Rule018BinomialOverBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_with_principal_values :
    rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], -36)]), ("d", [([], -18)]), ("x", [([], -6)])]
    rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
