module

public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules004To067
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsNormalizedBinomialPower

@[expose] public section
noncomputable section

/-! # Normalize the first binomial without changing the second -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower

/-- For integral `p` or positive real `a`, the factor pulled out is `a^p`. -/
def rubi01_01_03_03Rule067TwoBinomialPowersRewritingConstantScale : CalculusRule := { rubi01_01_03_03Rule067TwoBinomialPowersRewriting with
  id := "integration.rubi01_01_03_03Rule067TwoBinomialPowersRewritingConstantScale"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:52"
  result := .app2 .mul (.pow (.var "a") (.var "p")) (.var "I1")
  conditions := [.ne (.var "a") (.int 0), .or (.int (.var "p")) (.gt (.var "a") (.int 0))]
  offCutComplex := [] }

local notation "W" => Expr.pow (Expr.app2 OSR.BinaryOperation.add (Expr.var "c")
  (Expr.app2 OSR.BinaryOperation.mul (Expr.var "d") (Expr.pow (Expr.var "x") (Expr.var "n")))) (Expr.var "q")

theorem rubi01_01_03_03Rule067TwoBinomialPowersRewritingConstantScale_holds_real :
    rubi01_01_03_03Rule067TwoBinomialPowersRewritingConstantScale.HoldsForAllExponents .real :=
  normalizedBinomialConstantScale_holds_real true W

theorem rubi01_01_03_03Rule067TwoBinomialPowersRewritingConstantScale_holds_complex :
    rubi01_01_03_03Rule067TwoBinomialPowersRewritingConstantScale.HoldsForAllExponents .complex :=
  normalizedBinomialConstantScale_holds_complex true W

end OSR.Rubi
