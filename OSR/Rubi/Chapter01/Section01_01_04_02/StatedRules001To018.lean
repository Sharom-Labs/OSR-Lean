module

public import OSR.Core.Calculus
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.4.2: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.4.2 #17 -/
def rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution : CalculusRule where
  id := "integration.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "j") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "j", "n", "m"]
  conditions := [.eq (.var "m") (.app2 .add (.app2 .mul (.var "j") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "n") (.var "j"),
    .ne (.var "b") (.int 0)]
  priority := 19074
  description := "RUBI 1.1.4.2 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:17" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#17"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.4.2 #1 -/
def rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution : CalculusRule where
  id := "integration.rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.var "j") (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.var "b") (.var "x"))) (.var "p")))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "j", "b", "n", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "n") (.var "j"),
    .int (.app2 .mul (.var "j") (.pow (.var "n") (.int (-1)))),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201429
  description := "RUBI 1.1.4.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:1" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#1"

/-- RUBI 1.1.4.2 #2 -/
def rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm : CalculusRule where
  id := "integration.rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.app2 .add (.var "j") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["c", "m", "a", "j", "b", "n", "p"]
  conditions := [.ne (.var "n") (.var "j"),
    .eq (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)) (.int 0),
    .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  priority := 201430
  description := "RUBI 1.1.4.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:2" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#2"

/-- RUBI 1.1.4.2 #3 -/
def rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction : CalculusRule where
  id := "integration.rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.app2 .add (.var "j") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "j")) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "j")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["c", "m", "a", "j", "b", "n", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "n") (.var "j"),
    .int (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))) (.int (-1)))),
    .gt (.int (-1)) (.var "p"),
    .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201431
  description := "RUBI 1.1.4.2 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:3" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#3"

/-- RUBI 1.1.4.2 #4 -/
def rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction : CalculusRule where
  id := "integration.rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.app2 .add (.var "j") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.var "j")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "a", "j", "b", "n", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "n") (.var "j"),
    .int (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))) (.int (-1)))),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1)) (.int 0),
    .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
    .or (.int (.var "n")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201432
  description := "RUBI 1.1.4.2 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:4" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#4"

/-- RUBI 1.1.4.2 #6 -/
def rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution : CalculusRule where
  id := "integration.rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.var "j") (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.var "b") (.var "x"))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "j", "b", "n", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "n") (.var "j"),
    .int (.app2 .mul (.var "j") (.pow (.var "n") (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .ne (.pow (.var "n") (.int 2)) (.int 1),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201434
  description := "RUBI 1.1.4.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:6" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#6"

/-- RUBI 1.1.4.2 #8 -/
def rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction : CalculusRule where
  id := "integration.rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.pow (.app2 .mul (.pow (.var "c") (.var "n")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["c", "m", "a", "j", "b", "n", "p"]
  conditions := [.nint (.var "p"),
    .gt (.var "j") (.int 0),
    .gt (.var "n") (.var "j"),
    .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
    .or (.int (.var "n")) (.gt (.var "c") (.int 0)),
    .gt (.var "p") (.int 0),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1)),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201436
  description := "RUBI 1.1.4.2 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:8" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#8"

/-- RUBI 1.1.4.2 #9 -/
def rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction : CalculusRule where
  id := "integration.rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.var "p")) (.pow (.app2 .mul (.pow (.var "c") (.var "j")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.var "j"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["c", "m", "a", "j", "b", "n", "p"]
  conditions := [.nint (.var "p"),
    .gt (.var "j") (.int 0),
    .gt (.var "n") (.var "j"),
    .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
    .or (.int (.var "n")) (.gt (.var "c") (.int 0)),
    .gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201437
  description := "RUBI 1.1.4.2 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:9" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#9"

/-- RUBI 1.1.4.2 #10 -/
def rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction : CalculusRule where
  id := "integration.rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.app2 .mul (.int (-1)) (.var "n"))) (.var "j")) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["c", "m", "a", "j", "b", "n", "p"]
  conditions := [.nint (.var "p"),
    .gt (.var "j") (.int 0),
    .gt (.var "n") (.var "j"),
    .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
    .or (.int (.var "n")) (.gt (.var "c") (.int 0)),
    .gt (.int (-1)) (.var "p"),
    .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201438
  description := "RUBI 1.1.4.2 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:10" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#10"

/-- RUBI 1.1.4.2 #11 -/
def rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction : CalculusRule where
  id := "integration.rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.app2 .add (.var "j") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "j")) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "j")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["c", "m", "a", "j", "b", "n", "p"]
  conditions := [.nint (.var "p"),
    .gt (.var "j") (.int 0),
    .gt (.var "n") (.var "j"),
    .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
    .or (.int (.var "n")) (.gt (.var "c") (.int 0)),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201439
  description := "RUBI 1.1.4.2 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:11" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#11"

/-- RUBI 1.1.4.2 #12 -/
def rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction : CalculusRule where
  id := "integration.rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.app2 .mul (.int (-1)) (.var "n"))) (.var "j")) (.int 1))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "a", "j", "b", "n", "p"]
  conditions := [.nint (.var "p"),
    .gt (.var "j") (.int 0),
    .gt (.var "n") (.var "j"),
    .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
    .or (.int (.var "n")) (.gt (.var "c") (.int 0)),
    .gt (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1)) (.app2 .mul (.int (-1)) (.var "n"))) (.var "j")) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201440
  description := "RUBI 1.1.4.2 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:12" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#12"

/-- RUBI 1.1.4.2 #13 -/
def rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction : CalculusRule where
  id := "integration.rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.app2 .add (.var "j") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.var "j")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "a", "j", "b", "n", "p"]
  conditions := [.nint (.var "p"),
    .gt (.var "j") (.int 0),
    .gt (.var "n") (.var "j"),
    .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
    .or (.int (.var "n")) (.gt (.var "c") (.int 0)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1)),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201441
  description := "RUBI 1.1.4.2 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:13" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#13"

/-- RUBI 1.1.4.2 #14 -/
def rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution : CalculusRule where
  id := "integration.rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.var "j") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))))) (.var "p")))]
  substs := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.int 1))))]
  independent := ["m", "a", "j", "b", "n", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "n") (.var "j"),
    .int (.app2 .mul (.var "j") (.pow (.var "n") (.int (-1)))),
    .ne (.var "m") (.int (-1)),
    .int (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))),
    .nint (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201442
  description := "RUBI 1.1.4.2 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:14" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#14"

/-- RUBI 1.1.4.2 #16 -/
def rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction : CalculusRule where
  id := "integration.rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "p")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.pow (.var "c") (.var "j")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.var "j"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["c", "m", "a", "j", "b", "n", "p"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .ne (.var "n") (.var "j"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1)) (.int 0),
    .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201444
  description := "RUBI 1.1.4.2 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:16" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#16"

/-- RUBI 1.1.4.2 #18 -/
def rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction : CalculusRule where
  id := "integration.rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.app2 .add (.var "j") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "j")) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "j")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["c", "m", "a", "j", "b", "n", "p"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .ne (.var "n") (.var "j"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1)) (.int 0),
    .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201446
  description := "RUBI 1.1.4.2 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:18" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#18"

end

end OSR.Rubi
