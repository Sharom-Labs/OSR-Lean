module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules029To031WithSqrtOfSumWithSqrtQuadraticBinomial

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

/-- This variant uses the same head meanings as the original formula. -/
def rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewriting.heads : List HeadSemantics := rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03.heads

/-- Instance: `a = -1`, `b = c = d = e = 1`, at `x = 1`. -/
theorem rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewriting.heads
      rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewriting .complex :=
  rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03_holds_complex

end OSR.Rubi
