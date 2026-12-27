module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsRule024AndUnreleasedRule019OfQuadraticPowerInClosedForm
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules007To012AndUnreleasedRule015
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsRules007To012AndUnreleasedRule015OfQuadraticPowerByRewriting

@[expose] public section

/-!
# Rules of section 1.2.1.1 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_01Rule024QuadraticPowerClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_01_01Rule024QuadraticPowerClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_01_01Rule024QuadraticPowerClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_01Rule024QuadraticPowerClosedFormAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAnyCoefficients_holds_with_principal_values :
    rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAnyCoefficients_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
