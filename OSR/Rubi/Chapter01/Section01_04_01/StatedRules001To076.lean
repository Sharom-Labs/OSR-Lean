module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:56"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p"))
  result := .app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "p")) (.var "I1")
  integrals := [("I1",.var "u")]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)),
    .ne (.var "u") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "p", "u"]
  priority := 2086
  description := "Normalize a binomial or a quotient while carrying its common weight through the residual primitive."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#56", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:57"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")) (.int (-1))))]
  conditions := [.gt (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.int (0)), .gt (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.pow (.var "b") (.int (-1))))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "u"]
  priority := 2087
  description := "Normalize a binomial or a quotient while carrying its common weight through the residual primitive."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#57", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:66"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p")))]
  conditions := []
  independent := ["a", "b", "c", "d", "n", "p", "u"]
  priority := 2094
  description := "Normalize a binomial or a quotient while carrying its common weight through the residual primitive."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#66", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:42"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1)))), .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int (0)), .or (.int (.var "p")) (.gt (.var "a1") (.int (0))), .or (.int (.var "p")) (.gt (.var "a2") (.int (0)))]
  independent := ["a1", "a2", "b1", "b2", "c", "d", "n", "non2", "p", "q", "u"]
  priority := 2073
  description := "Normalize products of affine factors or complete a repeated square inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#42", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:43"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "e") (.pow (.var "x") (.var "n2")))) (.var "q"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.var "q")))]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1)))), .eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int (0)), .or (.int (.var "p")) (.gt (.var "a1") (.int (0))), .or (.int (.var "p")) (.gt (.var "a2") (.int (0)))]
  independent := ["a1", "a2", "b1", "b2", "c", "d", "e", "n", "n2", "non2", "p", "q", "u"]
  priority := 2074
  description := "Normalize products of affine factors or complete a repeated square inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#43", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_01Rule046FourBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule046FourBinomialPowersRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:46"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e1") (.app2 .mul (.var "f1") (.pow (.var "x") (.var "n2")))) (.var "r"))) (.pow (.app2 .add (.var "e2") (.app2 .mul (.var "f2") (.pow (.var "x") (.var "n2")))) (.var "r"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .mul (.var "e1") (.var "e2")) (.app2 .mul (.app2 .mul (.var "f1") (.var "f2")) (.pow (.var "x") (.var "n")))) (.var "r")))]
  conditions := [.eq (.var "n2") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1)))), .eq (.app2 .add (.app2 .mul (.var "e2") (.var "f1")) (.app2 .mul (.var "e1") (.var "f2"))) (.int (0)), .or (.int (.var "r")) (.gt (.var "e1") (.int (0))), .or (.int (.var "r")) (.gt (.var "e2") (.int (0)))]
  independent := ["a", "b", "c", "d", "e1", "e2", "f1", "f2", "n", "n2", "p", "q", "r"]
  priority := 2077
  description := "Normalize products of affine factors or complete a repeated square inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#46", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:52"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (2)) (.var "q")))) (.var "p")))]
  conditions := [.int (.var "q"), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)),
    .ne (.var "u") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q", "u"]
  priority := 2083
  description := "Normalize products of affine factors or complete a repeated square inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#52", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:53"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2)))) (.var "d")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.var "q"))) (.var "p")))]
  conditions := [.int (.var "q"), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0)),
    .ne (.var "u") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q", "u"]
  priority := 2084
  description := "Normalize products of affine factors or complete a repeated square inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#53", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:55"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "e")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.var "p")))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "n", "p", "u"]
  priority := 2085
  description := "Normalize products of affine factors or complete a repeated square inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#55", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rubi01_04_01Rule034TwoFunctionPowersRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule034TwoFunctionPowersRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:34"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.pow (.var "v") (.var "m")) (.pow (.app2 .mul (.var "b") (.var "v")) (.var "n"))) (.var "Fx")
  result := .app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "b") (.var "m")) (.int (-1)))) (.var "I1")
  integrals := [("I1",.app2 .mul (.pow (.app2 .mul (.var "b") (.var "v")) (.app2 .add (.var "m") (.var "n"))) (.var "Fx"))]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "Fx") (.int 0),
    .ne (.var "v") (.int 1)]
  independent := ["Fx", "b", "m", "n", "v"]
  priority := 2067
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:2"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "p") (.var "q")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p")))]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .int (.var "p"),
    .ne (.var "u") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "p", "q", "u"]
  priority := 2041
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:16"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v"))) (.var "m"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "v"))) (.app2 .mul (.var "C") (.pow (.var "v") (.int (2)))))
  result := .app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "b") (.int (2))) (.int (-1)))) (.var "I1")
  integrals := [("I1",.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v"))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.var "v"))))]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "C"))) (.int (0)), .ge (.int (-1)) (.var "m"),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0)]
  independent := ["A", "B", "C", "a", "b", "m", "u", "v"]
  priority := 2051
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07 : CalculusRule where
  id := "integration.rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a1", "b1", "a2", "b2", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0)]
  priority := 3040
  description := "RUBI 1.1.1.7 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:6" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#6"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.3.4 #15 -/
def rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1)))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "n", "p", "m"]
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0)), .ne (.var "c") (.int 0)]
  priority := 19008
  description := "RUBI 1.3.4 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:15" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#15"

/-- RUBI 1.3.4 #14 -/
def rubi01_04_01Rule068BinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_04_01Rule068BinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:14"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1)))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.ne (.var "c") (.int 0)]
  priority := 19072
  description := "RUBI 1.3.4 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:14" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#14"

/-- RUBI 1.3.4 #21 -/
def rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.app2 .add (.var "m") (.int 1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.pow (.var "d") (.app2 .mul (.int 2) (.var "n"))) (.int (-1)))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "n", "p", "m", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (-2)) (.var "n")), .or (.int (.var "m")) (.gt (.var "d") (.int 0)), .or (.int (.app2 .mul (.int 2) (.var "n"))) (.gt (.var "d") (.int 0)), .ne (.var "d") (.int 0)]
  priority := 19073
  description := "RUBI 1.3.4 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:21" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#21"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.3.4 #20 -/
def rubi01_04_01Rule074TrinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_04_01Rule074TrinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:20"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.pow (.var "d") (.app2 .mul (.int 2) (.var "n"))) (.int (-1)))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (-2)) (.var "n")), .or (.int (.app2 .mul (.int 2) (.var "n"))) (.gt (.var "d") (.int 0)), .ne (.var "d") (.int 0)]
  priority := 19329
  description := "RUBI 1.3.4 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:20" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#20"

/-- RUBI 1.3.4 #18 -/
def rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.app2 .add (.var "m") (.int 1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "n", "p", "m", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .or (.int (.var "m")) (.gt (.var "d") (.int 0)), .ne (.var "d") (.int 0)]
  priority := 19395
  description := "RUBI 1.3.4 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:18" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#18"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.3.4 #17 -/
def rubi01_04_01Rule071TrinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_04_01Rule071TrinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:17"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "n2")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .ne (.var "d") (.int 0)]
  priority := 19650
  description := "RUBI 1.3.4 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:17" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#17"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.4.1 #1 -/
def rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.var "p")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["u", "c", "d", "n", "a", "b", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .or (.int (.var "p")) (.nint (.var "n")),
    .ne (.var "u") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203137
  description := "RUBI 1.4.1 #1"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:1" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#1"

/-- RUBI 1.4.1 #67 -/
def rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.var "Fx"))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p"))) (.var "Fx")))]
  independent := ["m", "a", "b", "n", "p", "Fx"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "Fx") (.int 0)]
  priority := 203139
  description := "RUBI 1.4.1 #67"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:67" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#67"

/-- RUBI 9.1 #20 -/
def rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "n")))
  result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.app2 .add (.var "m") (.var "n")))))]
  independent := ["u", "a", "b", "v", "m", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203145
  description := "RUBI 9.1 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:20" "9 Miscellaneous/9.1 Integrand simplification rules.m#20"

/-- RUBI 9.1 #21 -/
def rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "n")))
  result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.app2 .add (.var "m") (.var "n")))))]
  independent := ["u", "a", "b", "v", "m", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0),
    .nint (.var "m"),
    .nint (.var "n"),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203146
  description := "RUBI 9.1 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:21" "9 Miscellaneous/9.1 Integrand simplification rules.m#21"

/-- RUBI 9.1 #24 -/
def rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "q")))) (.var "p")))
  result := (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "a") (.int (-1)))) (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "m") (.var "p")))) (.pow (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))))]
  independent := ["u", "a", "b", "n", "m", "c", "d", "q", "p"]
  conditions := [.eq (.var "q") (.app2 .mul (.int (-1)) (.var "n")),
    .int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.int 0),
    .or (.nint (.var "m")) (.ge (.var "n") (.int 0)),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203149
  description := "RUBI 9.1 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:24" "9 Miscellaneous/9.1 Integrand simplification rules.m#24"

/-- RUBI 9.1 #16 -/
def rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "v")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.var "v")) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.pow (.var "b") (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.app2 .root (.app2 .mul (.var "b") (.var "v")) (.int 2))) (.pow (.app2 .root (.app2 .mul (.var "a") (.var "v")) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "v") (.app2 .add (.var "m") (.var "n")))))]
  independent := ["u", "a", "v", "m", "b", "n"]
  conditions := [.nint (.var "m"),
    .int (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .int (.app2 .add (.var "m") (.var "n")),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203165
  description := "RUBI 9.1 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:16" "9 Miscellaneous/9.1 Integrand simplification rules.m#16"

/-- RUBI 9.1 #17 -/
def rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "v")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.var "v")) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.var "b") (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.app2 .root (.app2 .mul (.var "a") (.var "v")) (.int 2))) (.pow (.app2 .root (.app2 .mul (.var "b") (.var "v")) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "v") (.app2 .add (.var "m") (.var "n")))))]
  independent := ["u", "a", "v", "m", "b", "n"]
  conditions := [.nint (.var "m"),
    .int (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .add (.var "m") (.var "n")),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203166
  description := "RUBI 9.1 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:17" "9 Miscellaneous/9.1 Integrand simplification rules.m#17"

/-- RUBI 9.1 #18 -/
def rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "v")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.var "v")) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .mul (.var "b") (.var "v")) (.var "n"))) (.pow (.pow (.app2 .mul (.var "a") (.var "v")) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "v") (.app2 .add (.var "m") (.var "n")))))]
  independent := ["u", "a", "v", "m", "b", "n"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .int (.app2 .add (.var "m") (.var "n")),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203167
  description := "RUBI 9.1 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:18" "9 Miscellaneous/9.1 Integrand simplification rules.m#18"

/-- RUBI 1.3.4 #10 -/
def rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution : CalculusRule where
  id := "integration.rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "e", "a", "b", "n", "c", "d", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203187
  description := "RUBI 1.3.4 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:10" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#10"

/-- RUBI 1.3.4 #11 -/
def rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p"))))]
  independent := ["f", "m", "e", "a", "b", "n", "c", "d", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203188
  description := "RUBI 1.3.4 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:11" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#11"

/-- RUBI 1.3.4 #16 -/
def rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1)))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "m", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.int (-1))))]
  priority := 203195
  description := "RUBI 1.3.4 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:16" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#16"

/-- The heads of `rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitution`. -/
noncomputable def rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #19 -/
def rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "d", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))]
  priority := 203198
  description := "RUBI 1.3.4 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:19" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#19"

/-- The heads of `rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitution`. -/
noncomputable def rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #22 -/
def rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:22"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.pow (.var "d") (.app2 .mul (.int 2) (.var "n"))) (.int (-1)))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "d", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (-2)) (.var "n")), .or (.int (.app2 .mul (.int 2) (.var "n"))) (.gt (.var "d") (.int 0)), .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))]
  priority := 203201
  description := "RUBI 1.3.4 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:22" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#22"

/-- The heads of `rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitution`. -/
noncomputable def rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
