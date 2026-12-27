module

public import OSR.Core.Calculus
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.IntervalBounds

@[expose] public section
noncomputable section

/-! # Copies of rules for powers of binomials. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def _root_.OSR.Rubi.rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionCopy : CalculusRule where
  id := "integration.rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m:24"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (2))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int (2))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .add (.var "n") (.int (1))))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1)))))) (.pow (.var "x") (.var "n"))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  priority := 1000
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#24", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def reciprocalOfMPlusOnePlusNTimesP : Expr := .pow (.app2 .add (.app2 .add (.var "m") (.int 1))
  (.app2 .mul (.var "n") (.var "p"))) (.int (-1))

def scaledMonomialPowerTimesScaledBinomialPower (k : Expr) : Expr := .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))
  (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
    (.pow (.app2 .mul (.var "c") (.var "x")) (.var "n")))) k)

def xTimesBinomialPowerTimesReciprocalExponent : Expr := .app2 .mul (.app2 .mul (.var "x") (scaledMonomialPowerTimesScaledBinomialPower (.var "p"))) reciprocalOfMPlusOnePlusNTimesP

def twoBinomialPowersWithPMinusOne : Expr := scaledMonomialPowerTimesScaledBinomialPower (.app2 .add (.var "p") (.int (-1)))

def aTimesNTimesPOverMPlusOnePlusNTimesP : Expr := .app2 .mul (.app2 .mul (.var "a") (.app2 .mul (.var "n") (.var "p"))) reciprocalOfMPlusOnePlusNTimesP

def _root_.OSR.Rubi.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy : CalculusRule where
  id := "integration.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponent"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:83"
  x := "x"
  shape := .antiderivRec
  body := scaledMonomialPowerTimesScaledBinomialPower (.var "p")
  result := .app2 .add xTimesBinomialPowerTimesReciprocalExponent (.app2 .mul aTimesNTimesPOverMPlusOnePlusNTimesP (.var "I1"))
  integrals := [("I1", twoBinomialPowersWithPMinusOne)]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.gt (.var "p") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.int 1))
    (.app2 .mul (.var "n") (.var "p"))) (.int 0)]
  priority := 19331
  description := "RUBI 1.1.3.2 #83: reduce p without an inverse scale"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:83", license := some "MIT"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#83"}]}

def scaledMonomialPowerMPlusNTimesBinomialPowerPMinusOne : Expr := .app2 .mul
  (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n")))
  (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
    (.pow (.app2 .mul (.var "c") (.var "x")) (.var "n")))) (.app2 .add (.var "p") (.int (-1))))

end

section
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.4.1 #11 -/
def _root_.OSR.Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy : CalculusRule where
  id := "integration.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "j", "n"]
  conditions := [.gt (.var "j") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))]
  priority := 9507
  description := "RUBI 1.1.4.1 #11"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:11" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p.m#11"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.3.3 #18 -/
def _root_.OSR.Rubi.rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionCopy : CalculusRule where
  id := "integration.rubi01_01_03_03Rule018BinomialPowerTimesBinomialReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))]
  independent := ["a", "b", "n", "p", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)]
  priority := 201161
  description := "Rubi 4.17.3.0 1.1.3.3 #18"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#18"

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.3.1 #35 -/
def _root_.OSR.Rubi.rubi01_01_03_01Rule035BinomialPowerRewritingCopy : CalculusRule where
  id := "integration.rubi01_01_03_01Rule035BinomialPowerRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:35"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .int (.var "p")]
  priority := 200996
  description := "Rubi 4.17.3.0 1.1.3.1 #35"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#35"

end

end OSR.Toolkit
