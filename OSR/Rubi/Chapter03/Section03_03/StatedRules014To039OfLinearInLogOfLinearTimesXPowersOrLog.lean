module

public import OSR.HeadSemantics
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReduction : CalculusRule where
  id := "integration.rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:25"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int (1)))), .ne (.var "q") (.int (-1)), .int (.var "p"), .gt (.var "p") (.int (0)),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p", "q", "r"]
  priority := 2943
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#25", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction : CalculusRule where
  id := "integration.rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:34"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "m")) (.var "n")) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 2952
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.heads : List HeadSemantics := []

def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReduction : CalculusRule where
  id := "integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:38"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "q") (.int (1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int (1))))) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "m")) (.var "n")) (.pow (.app2 .mul (.var "g") (.pow (.app2 .add (.var "q") (.int (1))) (.int (2)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int (1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int (1)))) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "q"]
  priority := 2956
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#38", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy : CalculusRule where
  id := "integration.rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "q", "r", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "q") (.int (-1)),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 3810
  description := "RUBI 3.3 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:22" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#22"

/-- The heads `rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #17 -/
def rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting : CalculusRule where
  id := "integration.rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f1") (.app2 .mul (.var "g1") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "f2") (.app2 .mul (.var "g2") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g1") (.var "g2")) (.pow (.app2 .mul (.var "f1") (.var "f2")) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f1") (.app2 .mul (.var "g1") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "f2") (.app2 .mul (.var "g2") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g1") (.var "g2")) (.pow (.app2 .mul (.var "f1") (.var "f2")) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f1", "g1", "f2", "g2", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "f2") (.var "g1")) (.app2 .mul (.var "f1") (.var "g2"))) (.int 0),
    .ne (.var "f1") (.int 0),
    .ne (.var "g1") (.int 0),
    .ne (.var "f2") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g1") (.var "g2")) (.pow (.app2 .mul (.var "f1") (.var "f2")) (.int (-1)))) (.pow (.var "x") (.int 2))))]
  priority := 11972
  description := "RUBI 3.3 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:17" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#17"

/-- The heads `rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #21 -/
def rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting : CalculusRule where
  id := "integration.rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int (-1))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "f") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p", "q"]
  conditions := [.eq (.var "m") (.var "q"),
    .int (.var "q")]
  priority := 3740
  description := "RUBI 3.3 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:21" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#21"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #20 -/
def rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitution"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x"))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "x")) (.pow (.var "e") (.int (-1)))) (.var "q")) (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "i"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "i") (.var "x")) (.pow (.var "e") (.int (-1))))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "n", "p", "q", "r"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .or (.int (.var "p")) (.int (.var "r")),
    .or (.int (.var "p")) (.gt (.var "r") (.int 0)),
    .or (.gt (.var "p") (.int 0)) (.int (.var "r")),
    .or (.gt (.var "p") (.int 0)) (.gt (.var "r") (.int 0)),
    .int (.app2 .mul (.int 2) (.var "r")),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19069
  description := "RUBI 3.3 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:20" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#20"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #14 -/
def rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution : CalculusRule where
  id := "integration.rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "g") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "e", "f", "g"]
  conditions := [.eq (.var "c") (.app2 .mul (.int 2) (.var "d")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.var "f")) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "g"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0)]
  priority := 19324
  description := "RUBI 3.3 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:14" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#14"

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology

/-- integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy -/
def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy : CalculusRule where
  id := "integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "q") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1)))) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "m")) (.var "n")) (.pow (.app2 .mul (.var "g") (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1))) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))), (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))]
  priority := 540
  description := "integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:30" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#30"

/-- The heads `rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads : List HeadSemantics := []

/-- integration.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction -/
def rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction : CalculusRule where
  id := "integration.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))), (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))]
  priority := 550
  description := "integration.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:29" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#29"

/-- The heads `rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction.heads : List HeadSemantics := []

/-- integration.rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy -/
def rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy : CalculusRule where
  id := "integration.rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "m")) (.var "n")) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 600
  description := "integration.rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:27" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#27"

/-- The heads `rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- log(c/(d + e x)) = log(c/(2 d)) + log(2 d/(d + e x)) over f + g x² -/
def rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1))))))) (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.var "f")) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "g"))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.int 0)]
  priority := 4300
  description := "log(c/(d + e x)) = log(c/(2 d)) + log(2 d/(d + e x)) over f + g x²"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:15" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#15"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #31 -/
def rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction : CalculusRule where
  id := "integration.rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 1000
  description := "RUBI 3.3 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:31" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#31"

/-- The heads `rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.3 #18 -/
def rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting : CalculusRule where
  id := "integration.rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q"))))]
  independent := ["f", "g", "r", "q", "a", "b", "c", "d", "e", "n", "p"]
  conditions := []
  priority := 203635
  description := "RUBI 3.3 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:18" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#18"

/-- RUBI 3.3 #19 -/
def rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting : CalculusRule where
  id := "integration.rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .mul (.var "c") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))))]
  independent := ["m", "c", "d", "e", "f", "g"]
  conditions := []
  priority := 203636
  description := "RUBI 3.3 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:19" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#19"

/-- RUBI 3.3 #23 -/
def rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting : CalculusRule where
  id := "integration.rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q")))))]
  independent := ["h", "m", "f", "g", "r", "q", "a", "b", "c", "d", "e", "n", "p"]
  conditions := []
  priority := 203642
  description := "RUBI 3.3 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:23" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#23"

/-- RUBI 3.3 #28 -/
def rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated : CalculusRule where
  id := "integration.rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))))]
  independent := ["f", "m", "a", "b", "c", "d", "e", "n", "p"]
  priority := 203650
  description := "RUBI 3.3 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:28" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#28"

end

end OSR.Rubi
