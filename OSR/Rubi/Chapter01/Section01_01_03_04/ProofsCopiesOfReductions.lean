module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRule019XPowerTimesBinomialPowerTimesBinomialReduction

@[expose] public section

namespace OSR.Rubi

/-- Instance: `d = 2`, other coefficients and exponents `1`, at `x = 1`. -/
theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision_holds_real :
    rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision_holds_real

/-- Instance: `d = 2`, other coefficients and exponents `1`, at `x = 1`. -/
theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision_holds_complex :
    rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision_holds_off_all_cuts

end OSR.Rubi
