module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_05.StatedRules015To016
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionRule

/-! # Hold inverse hyperbolic integrals unevaluated for any defined exponent -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

/-- Return the original integral unevaluated without an exponent-selection test. -/
def rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluatedForAnyExponent : CalculusRule :=
  { rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluated with
    id := "integration.rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluatedForAnyExponent"
    conditions := []
    description := "Keep the integral unevaluated for any defined binomial exponent" }

theorem rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluatedForAnyExponent_holds_real :
    rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluatedForAnyExponent.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluatedForAnyExponent_holds_complex :
    rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluatedForAnyExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

/-- Return the original integral unevaluated without an exponent-selection test. -/
def rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluatedForAnyExponent : CalculusRule :=
  { rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluated with
    id := "integration.rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluatedForAnyExponent"
    conditions := []
    description := "Keep the integral unevaluated for any defined binomial exponent" }

theorem rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluatedForAnyExponent_holds_real :
    rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluatedForAnyExponent.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluatedForAnyExponent_holds_complex :
    rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluatedForAnyExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end OSR.Rubi
