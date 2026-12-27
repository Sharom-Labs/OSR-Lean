module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_06.StatedRules001To020
public import OSR.Toolkit.PowersAsBinomialSums
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Expand both natural powers in the product of three binomials -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Toolkit

/-- Multiply out the last two binomials without restricting the first power. -/
def rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluatedWithDoubleBinomialExpansion : CalculusRule :=
  let source := rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated
  let orders := [.int (.var "q"), .ge (.var "q") (.int 0), .int (.var "r"), .ge (.var "r") (.int 0)]
  { source with
    id := "integration.rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluatedWithDoubleBinomialExpansion"
    integrals := [("I1", source.body.withBinomialSums orders)]
    description := "Expand both natural binomial powers without changing the remaining weight"
    conditions := orders }

noncomputable def rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluatedWithDoubleBinomialExpansion.heads : List HeadSemantics := [Heads.binomialSum]

theorem rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluatedWithDoubleBinomialExpansion_holds_real :
    rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluatedWithDoubleBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluatedWithDoubleBinomialExpansion.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomialSum {}

theorem rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluatedWithDoubleBinomialExpansion_holds_complex :
    rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluatedWithDoubleBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluatedWithDoubleBinomialExpansion.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomialSum {}

end OSR.Rubi
