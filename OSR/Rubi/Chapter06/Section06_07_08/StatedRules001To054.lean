module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m:17"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int (1))))) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.pow (.var "d") (.int (2)))) (.var "e")) (.pow (.var "n") (.int (2)))) (.pow (.var "p") (.int (2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int (1))) (.int (2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int (1))))) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.pow (.var "d") (.int (2)))) (.var "e")) (.pow (.var "n") (.int (2)))) (.pow (.var "p") (.int (2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int (1))) (.int (2))))) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.pow (.var "d") (.int (2)))) (.pow (.var "n") (.int (2)))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.pow (.var "d") (.int (2)))) (.pow (.var "n") (.int (2)))) (.pow (.var "p") (.int (2)))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int (1))) (.int (2))))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2)))))))]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (1)), .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.pow (.var "d") (.int (2)))) (.pow (.var "n") (.int (2)))) (.pow (.var "p") (.int (2)))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int (1))) (.int (2))))) (.int (0)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  priority := 6146
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#17", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 6.7.8 #13 -/
def rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))))
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 9829
  description := "RUBI 6.7.8 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:13" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#13"

/-- The heads `rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #14 -/
def rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))))
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 9830
  description := "RUBI 6.7.8 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:14" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#14"

/-- The heads `rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #15 -/
def rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy : CalculusRule where
  id := "integration.rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["e", "m", "d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 9831
  description := "RUBI 6.7.8 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:15" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#15"

/-- The heads `rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #16 -/
def rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["e", "m", "d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 9832
  description := "RUBI 6.7.8 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:16" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#16"

/-- The heads `rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section06_07_08.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- RUBI 6.7.8 #3 -/
def rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "x")) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)]
  priority := 11866
  description := "RUBI 6.7.8 #3"
  provenance := Section06_07_08.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:3" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#3"

/-- RUBI 6.7.8 #4 -/
def rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:4"
  shape := .antideriv; x := "x"
  body := (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "x")) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)]
  priority := 11867
  description := "RUBI 6.7.8 #4"
  provenance := Section06_07_08.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:4" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#4"

/-- RUBI 6.7.8 #5 -/
def rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.var "x")) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))))]
  independent := ["d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 11868
  description := "RUBI 6.7.8 #5"
  provenance := Section06_07_08.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:5" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#5"

/-- The heads `rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #6 -/
def rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.var "x")) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))))]
  independent := ["d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 11869
  description := "RUBI 6.7.8 #6"
  provenance := Section06_07_08.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:6" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#6"

/-- The heads `rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 6.7.8 #47 -/
def rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction : CalculusRule where
  id := "integration.rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "b") (.var "x"))]
  priority := 11960
  description := "RUBI 6.7.8 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:47" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#47"

/-- The heads `rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #48 -/
def rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction : CalculusRule where
  id := "integration.rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "b") (.var "x"))]
  priority := 11967
  description := "RUBI 6.7.8 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:48" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#48"

/-- The heads `rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #49 -/
def rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction : CalculusRule where
  id := "integration.rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["m", "a", "n", "b"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.int (-1))),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "b") (.var "x"))]
  priority := 11976
  description := "RUBI 6.7.8 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:49" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#49"

/-- The heads `rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #50 -/
def rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction : CalculusRule where
  id := "integration.rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["m", "a", "n", "b"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.int (-1))),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "b") (.var "x"))]
  priority := 11985
  description := "RUBI 6.7.8 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:50" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#50"

/-- The heads `rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 6.7.8 #25 -/
def rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion : CalculusRule where
  id := "integration.rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.var "a") (.var "d"))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))))]
  independent := ["i", "r", "h", "e", "f", "g", "m", "q", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))), (.var "x")]
  priority := 12019
  description := "RUBI 6.7.8 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:25" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#25"

/-- The heads `rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #26 -/
def rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion : CalculusRule where
  id := "integration.rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.var "a") (.var "d"))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))))]
  independent := ["i", "r", "h", "e", "f", "g", "m", "q", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))), (.var "x")]
  priority := 12025
  description := "RUBI 6.7.8 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:26" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#26"

/-- The heads `rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 6.7.8 #21 -/
def rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["e", "m", "d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19051
  description := "RUBI 6.7.8 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:21" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#21"

/-- The heads `rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #34 -/
def rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:34"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .coth (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .coth (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["e", "m", "d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19052
  description := "RUBI 6.7.8 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:34" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#34"

/-- The heads `rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 6.7.8 #12 -/
def rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:12"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19306
  description := "RUBI 6.7.8 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:12" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#12"

/-- The heads `rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #33 -/
def rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:33"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .tanh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .tanh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["e", "m", "d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19307
  description := "RUBI 6.7.8 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:33" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#33"

/-- The heads `rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #46 -/
def rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:46"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .csch (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .csch (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["e", "m", "d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19308
  description := "RUBI 6.7.8 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:46" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#46"

/-- The heads `rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #11 -/
def rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:11"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19370
  description := "RUBI 6.7.8 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:11" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#11"

/-- The heads `rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #30 -/
def rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:30"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .coth (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .coth (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19371
  description := "RUBI 6.7.8 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:30" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#30"

/-- The heads `rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 6.7.8 #29 -/
def rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:29"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .tanh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .tanh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19627
  description := "RUBI 6.7.8 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:29" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#29"

/-- The heads `rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #40 -/
def rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:40"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .csch (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .csch (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19628
  description := "RUBI 6.7.8 #40"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:40" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#40"

/-- The heads `rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #22 -/
def rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:22"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["e", "m", "d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19691
  description := "RUBI 6.7.8 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:22" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#22"

/-- The heads `rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #39 -/
def rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:39"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sech (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sech (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19692
  description := "RUBI 6.7.8 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:39" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#39"

/-- The heads `rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 6.7.8 #1 -/
def rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sinh (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.var "b")) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.var "b"))) (.int (-1))))) (.var "p")))]
  independent := ["b", "c", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 206843
  description := "RUBI 6.7.8 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:1" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#1"

/-- The heads `rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #2 -/
def rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cosh (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.var "b")) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.var "b"))) (.int (-1))))) (.var "p")))]
  independent := ["b", "c", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 206844
  description := "RUBI 6.7.8 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:2" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#2"

/-- The heads `rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #7 -/
def rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.pow (.var "b") (.var "p"))) (.pow (.var "d") (.var "p"))) (.pow (.var "p") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.pow (.var "p") (.int (-1)))))) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "d") (.int 2))) (.var "p"))) (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.var "p") (.int (-1))))))) (.var "p")))]
  independent := ["d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1))) (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 206849
  description := "RUBI 6.7.8 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:7" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#7"

/-- The heads `rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #8 -/
def rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.int 2) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.var "d") (.int 2))) (.var "p"))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.pow (.var "p") (.int (-1)))))) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "d") (.int 2))) (.var "p"))) (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.var "p") (.int (-1))))))) (.var "p")))]
  independent := ["d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1))) (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 206850
  description := "RUBI 6.7.8 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:8" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#8"

/-- The heads `rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #9 -/
def rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")))) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")))) (.int (-1))))) (.var "p"))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")))) (.int (-1))))), (.var "x")]
  priority := 206851
  description := "RUBI 6.7.8 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:9" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#9"

/-- The heads `rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #10 -/
def rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")))) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")))) (.int (-1))))) (.var "p"))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")))) (.int (-1))))), (.var "x")]
  priority := 206852
  description := "RUBI 6.7.8 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:10" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#10"

/-- The heads `rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #17 -/
def rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "m") (.int 1)) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.pow (.var "b") (.var "p"))) (.pow (.var "d") (.var "p"))) (.pow (.var "p") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.var "p") (.int (-1)))))) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))) (.pow (.var "x") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "p") (.int (-1))))))) (.var "p"))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.var "m") (.int (-1))]
  offCutComplex := [(.var "x")]
  priority := 206859
  description := "RUBI 6.7.8 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:17" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#17"

/-- The heads `rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #18 -/
def rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.int 2) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.var "p") (.int (-1)))))) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))) (.pow (.var "x") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "p") (.int (-1))))))) (.var "p"))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.var "m") (.int (-1))]
  offCutComplex := [(.var "x")]
  priority := 206860
  description := "RUBI 6.7.8 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:18" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#18"

/-- The heads `rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #19 -/
def rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")))) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "p")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")))) (.int (-1))))) (.var "p"))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")))) (.int (-1))))), (.var "x")]
  priority := 206861
  description := "RUBI 6.7.8 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:19" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#19"

/-- The heads `rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #20 -/
def rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")))) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "p")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")))) (.int (-1))))) (.var "p"))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")))) (.int (-1))))), (.var "x")]
  priority := 206862
  description := "RUBI 6.7.8 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:20" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#20"

/-- The heads `rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #27 -/
def rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:27"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .tanh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int (-1)) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 206869
  description := "RUBI 6.7.8 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:27" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#27"

/-- The heads `rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #28 -/
def rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:28"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .coth (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 206870
  description := "RUBI 6.7.8 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:28" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#28"

/-- The heads `rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #31 -/
def rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .tanh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int (-1)) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 206873
  description := "RUBI 6.7.8 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:31" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#31"

/-- The heads `rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #32 -/
def rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .coth (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 206874
  description := "RUBI 6.7.8 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:32" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#32"

/-- The heads `rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #35 -/
def rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:35"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sech (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "p")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.int (.var "p")]
  offCutComplex := [(.var "x")]
  priority := 206877
  description := "RUBI 6.7.8 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:35" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#35"

/-- The heads `rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #36 -/
def rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:36"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .csch (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "p")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.int (.var "p")]
  offCutComplex := [(.var "x")]
  priority := 206878
  description := "RUBI 6.7.8 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:36" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#36"

/-- The heads `rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #37 -/
def rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:37"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sech (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .sech (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 206879
  description := "RUBI 6.7.8 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:37" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#37"

/-- The heads `rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #38 -/
def rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:38"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .csch (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .csch (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 206880
  description := "RUBI 6.7.8 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:38" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#38"

/-- The heads `rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #41 -/
def rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sech (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "p")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.int (.var "p")]
  offCutComplex := [(.var "x")]
  priority := 206883
  description := "RUBI 6.7.8 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:41" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#41"

/-- The heads `rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #42 -/
def rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .csch (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "p")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.int (.var "p")]
  offCutComplex := [(.var "x")]
  priority := 206884
  description := "RUBI 6.7.8 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:42" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#42"

/-- The heads `rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #43 -/
def rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sech (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .sech (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 206885
  description := "RUBI 6.7.8 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:43" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#43"

/-- The heads `rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #44 -/
def rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .csch (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .csch (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 206886
  description := "RUBI 6.7.8 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:44" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#44"

/-- The heads `rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.8 #45 -/
def rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:45"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sech (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sech (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["e", "m", "d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 206887
  description := "RUBI 6.7.8 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:45" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#45"

/-- The heads `rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
