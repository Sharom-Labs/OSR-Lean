module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsIntegralQuarticFactors
public import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules026To041AndVersion4_16Rules001To005OfXPower
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedLocallyConstantFactor -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsLocallyConstantFactor

@[expose] public section

/-!
# Rules of section 1.2.2.2 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting_holds_with_principal_values :
    rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.HoldsWithPrincipalValuesWithHeads rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["k", "m", "p"]
    [("b", [([], 4)]), ("c", [([], 8)]), ("x", [([], -2)])]
    rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder_holds_with_principal_values :
    rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder.HoldsWithPrincipalValuesWithHeads rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["k", "m", "p"]
    [("b", [([], 4)]), ("c", [([], 8)]), ("x", [([], -2)])]
    rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting_holds_with_principal_values :
    rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.HoldsWithPrincipalValuesWithHeads rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["k", "m", "p"]
    [("b", [([], 4)]), ("c", [([], 8)]), ("x", [([], -2)])]
    rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder_holds_with_principal_values :
    rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder.HoldsWithPrincipalValuesWithHeads rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated ["k", "m", "p"]
    [("b", [([], 4)]), ("c", [([], 8)]), ("x", [([], -2)])]
    rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder_holds_complex (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
