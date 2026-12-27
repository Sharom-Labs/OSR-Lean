module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedAbsoluteValues
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsAbsoluteValues

@[expose] public section
noncomputable section

/-! # A reciprocal binomial normalization without an integer-part head -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower

/-- The absolute values make the denominator a magnitude. The quotient retains the
sign of the original power, including for odd integral orders. -/
def rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingWithoutIntegerPart : CalculusRule :=
  { rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingCorrected with
    id := "integration.rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingWithoutIntegerPart"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:57"
    result := rubi01_01_03_03Rule073TwoBinomialPowersRewritingCorrected.result
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))] }

def rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingWithoutIntegerPart.heads : List HeadSemantics := []

theorem rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingWithoutIntegerPart_holds_real :
    rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingWithoutIntegerPart.HoldsForAllExponentsWithHeads
      rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingWithoutIntegerPart.heads .real :=
  rubi01_01_03_03Rule073TwoBinomialPowersRewritingCorrected_holds_real

end OSR.Rubi
