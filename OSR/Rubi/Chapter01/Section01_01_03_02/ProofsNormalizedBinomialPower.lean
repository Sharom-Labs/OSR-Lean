module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NormalizedBinomialPower

@[expose] public section
noncomputable section

/-! # Normalizing a binomial by a nonzero constant -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

local notation "originalRule" => rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting

/-- For integral `p` or a positive real intercept, the normalizing factor is just `a^p`.
Neither the slope nor the inner exponent must be nonzero. -/
def rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale : CalculusRule := { originalRule with
  id := "integration.rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:81"
  result := .app2 .mul (.pow (.var "a") (.var "p")) (.var "I1")
  offCutComplex := []
  conditions := [.ne (.var "a") (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0))] }

local notation "rule" => rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale


theorem rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale_holds_real : (rule).HoldsForAllExponents .real :=
  normalized_binomial_constant_scale_holds_real false (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))

theorem rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale_holds_complex : (rule).HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  normalized_binomial_constant_scale_holds_complex false (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))

end OSR.Rubi
