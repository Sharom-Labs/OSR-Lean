module

public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules001To100
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.SymDeriv
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 10611
  description := "RUBI 4.7.9 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:15" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#15"

/-- integration.rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9527
  description := "RUBI 4.7.9 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:22" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#22"

/-- rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy with NeQ[b, 0] (numerically checked) -/
def rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9027
  description := "rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy with NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:25" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#25"

/-- rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion with NeQ[a, 0] (numerically checked) -/
def rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9039
  description := "rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion with NeQ[a, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:16" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#16"

/-- rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy with NeQ[Power[b, 2], 0]; NeQ[b, 0] (numerically checked) -/
def rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "b") (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))),
    ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9055
  description := "rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy with NeQ[Power[b, 2], 0]; NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:11" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#11"

/-- rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy with NeQ[Power[b, 2], 0]; NeQ[b, 0] (numerically checked) -/
def rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "b") (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))),
    ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9073
  description := "rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy with NeQ[Power[b, 2], 0]; NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:12" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#12"

/-- rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy with NeQ[b, 0] (numerically checked) -/
def rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9086
  description := "rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy with NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:1" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#1"

/-- rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy with NeQ[b, 0] (numerically checked) -/
def rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9100
  description := "rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy with NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:2" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#2"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.conditions rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.body rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.result rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : env "a" ^ 2 = env "b" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at h
    linear_combination h
  have hD0 : env "a" + env "b" * Real.sin (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n] at h
    first | tauto | (trace_state; sorry)
  have ha : env "a" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hb : env "b" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "a" = 0 := by nlinarith
    rw [this]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    have hB : Real.cos (env "c" + env "d" * t) ≠ 0 := by first | assumption | tauto | (intro h; simp_all) | (trace_state; sorry)
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ht ⊢
    generalize Real.cos (env "c" + env "d" * t) ^ kn = P at *
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sin (env "c" + env "d" * t) = S at *
    generalize Real.cos (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (-M*env "a"*env "b"/P) * hrel + (-M*S/P) * hab

theorem rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_real_integer_exponents : rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.conditions rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.body rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.result rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : env "a" ^ 2 = env "b" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at h
    linear_combination h
  have hD0 : env "a" + env "b" * Real.cos (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n] at h
    first | tauto | (trace_state; sorry)
  have ha : env "a" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hb : env "b" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "a" = 0 := by nlinarith
    rw [this]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    have hB : Real.sin (env "c" + env "d" * t) ≠ 0 := by first | assumption | tauto | (intro h; simp_all) | (trace_state; sorry)
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ht ⊢
    generalize Real.sin (env "c" + env "d" * t) ^ kn = P at *
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sin (env "c" + env "d" * t) = S at *
    generalize Real.cos (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (-M*env "a"*env "b"/P) * hrel + (-C*M/P) * hab

theorem rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.conditions rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.body rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.result rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : ¬ (env "a" ^ 2 + -env "b" ^ 2 = 0) := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] using h
  have hD0 : env "a" + env "b" * Real.sin (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n] at h
    first | tauto | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    have hB : Real.cos (env "c" + env "d" * t) ≠ 0 := by first | assumption | tauto | (intro h; simp_all) | (trace_state; sorry)
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ht ⊢
    generalize Real.cos (env "c" + env "d" * t) ^ kn = P at *
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sin (env "c" + env "d" * t) = S at *
    generalize Real.cos (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (-M*env "b"^2/P) * hrel

theorem rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_real_integer_exponents : rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.conditions rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.body rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.result rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : ¬ (env "a" ^ 2 + -env "b" ^ 2 = 0) := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] using h
  have hD0 : env "a" + env "b" * Real.cos (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n] at h
    first | tauto | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    have hB : Real.sin (env "c" + env "d" * t) ≠ 0 := by first | assumption | tauto | (intro h; simp_all) | (trace_state; sorry)
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ht ⊢
    generalize Real.sin (env "c" + env "d" * t) ^ kn = P at *
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sin (env "c" + env "d" * t) = S at *
    generalize Real.cos (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (-M*env "b"^2/P) * hrel

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.conditions rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.body
    rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.result rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.body →
      Real.cos (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one, RealFunctions.sec] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, RealFunctions.sec, (hD w hw).1]
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, Toolkit.intValue_real_neg_one, RealFunctions.sec, (hD w hw).1] at h ⊢
      exact h
  · filter_upwards with w
    simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.cos (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, RealFunctions.sec]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.cos (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.sec]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.cos (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one, RealFunctions.sec]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hZ0 : Real.cos (env "c" + env "d" * t) ≠ 0 := (hD t hF.self_of_nhds).1
    have hD0 := (hD t hF.self_of_nhds).2
    have ek : ((Real.cos (env "c" + env "d" * t))⁻¹) ^ k =
        ((Real.cos (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.cos (env "c" + env "d" * t))⁻¹) := by
      rw [← zpow_add_one₀ (inv_ne_zero hZ0), sub_add_cancel]
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.cos (env "c" + env "d" * t))⁻¹) ^ (k - 1) = Q1
    generalize Real.cos (env "c" + env "d" * t) = z at hZ0 hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.conditions rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.body
    rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.result rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, hsw] at hDw ⊢
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one, hsw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cot (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        Real.cos (env "c" + env "d" * t) * (Real.cot (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cot (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt⟩ := hD t hF.self_of_nhds
    have ek : (Real.cot (env "c" + env "d" * t)) ^ k =
        (Real.cot (env "c" + env "d" * t)) ^ (k - 1) * (Real.cot (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.cot (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cot (env "c" + env "d" * t)) ^ (k - 1) = Q1
    simp only [Real.cot_eq_cos_div_sin]
    generalize hE : env "a" + env "b" * Real.sin (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.conditions rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.body
    rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.result rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.body →
      Complex.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Complex.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, hm0, hk0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, hkk, hm0, hk0, hsw] at hDw ⊢
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, en1, hm0, hk1, Toolkit.intValue_complex_neg_one, hsw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.cot (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        Complex.cos (env "c" + env "d" * t) * (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.cot (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt⟩ := hD t hF.self_of_nhds
    have ek : (Complex.cot (env "c" + env "d" * t)) ^ k =
        (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) * (Complex.cot (env "c" + env "d" * t)) :=
        by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.cot (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) = Q1
    simp only [Complex.cot_eq_cos_div_sin]
    generalize hE : env "a" + env "b" * Complex.sin (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_real_integer_exponents : rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.body
    rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ (m < 0 → env "e" + env "f" * w ≠ 0) := by
    intro w h
    simp [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2.2
      simp [Defined, eval, FieldInterpretation.real, hkm, hkk, RealFunctions.csc, (hD w hw).1] at h ⊢
      exact h
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.csc, (hD w hw).1] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.sin (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.sin (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.body =
        (env "e" + env "f" * t) ^ m * ((Real.sin (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hZ0 : Real.sin (env "c" + env "d" * t) ≠ 0 := (hD t hF.self_of_nhds).1
    have hD0 := (hD t hF.self_of_nhds).2.1
    have ek : ((Real.sin (env "c" + env "d" * t))⁻¹) ^ k =
        ((Real.sin (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.sin (env "c" + env "d" * t))⁻¹) := by
      rw [← zpow_add_one₀ (inv_ne_zero hZ0), sub_add_cancel]
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.sin (env "c" + env "d" * t))⁻¹) ^ (k - 1) = Q1
    generalize Real.sin (env "c" + env "d" * t) = z at hZ0 hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.9 #1** with `b ≠ 0`, `m > 0` and `n > 0`: `sin / (a + b sin) = 1/b - (a/b) / (a + b sin)`. -/
theorem rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.conditions rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.result rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_n := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_n
    rw [h_n] at hg_n
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_n
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body → (env "a" + env "b" * I.sin (env "c" + env "d" * w)) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at h
    tauto
  have hD' : ∀ w, Defined I (Function.update env "x" w) rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body →
      Defined I (Function.update env "x" w) rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body := fun _ h => h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, hk_n, e1, e1', Toolkit.toInt_neg_one, hA]
      exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩
    · filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, hk_n, e1, e1', Toolkit.toInt_neg_one, hA]
      exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩
  · exact Eventually.of_forall fun w => by
      simp [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hb0]
  · simp only [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ (j - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, e1, e1']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ (j - 1) * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, e1, e1', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ j * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, eval, hk_m, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.result) =
        fun w => 1 * (env "b")⁻¹ * Φ "I1" w + -1 * env "a" * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hS : I.sin (env "c" + env "d" * t) ^ j = I.sin (env "c" + env "d" * t) ^ (j - 1) * I.sin (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hS]
    have hAA : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ ht
    have hbb : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.sin (env "c" + env "d" * t) ^ (j - 1) = R
    generalize (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "b")⁻¹ = bi at hbb ⊢
    linear_combination (-((P * R) * bi)) * hAA + ((P * R) * I.sin (env "c" + env "d" * t) * Ai) * hbb

theorem rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real :=
  rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .complex :=
  rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

/-- **4.7.9 #2** with `b ≠ 0`, `m > 0` and `n > 0`: `cos / (a + b cos) = 1/b - (a/b) / (a + b cos)`. -/
theorem rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.conditions rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.body rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.result rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_n := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_n
    rw [h_n] at hg_n
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_n
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.body → (env "a" + env "b" * I.cos (env "c" + env "d" * w)) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at h
    tauto
  have hD' : ∀ w, Defined I (Function.update env "x" w) rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.body →
      Defined I (Function.update env "x" w) rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.body := fun _ h => h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, hk_n, e1, e1', Toolkit.toInt_neg_one, hA]
      exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩
    · filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, hk_n, e1, e1', Toolkit.toInt_neg_one, hA]
      exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩
  · exact Eventually.of_forall fun w => by
      simp [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hb0]
  · simp only [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) ^ (j - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, e1, e1']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) ^ (j - 1) * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, e1, e1', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) ^ j * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, eval, hk_m, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.result) =
        fun w => 1 * (env "b")⁻¹ * Φ "I1" w + -1 * env "a" * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hS : I.cos (env "c" + env "d" * t) ^ j = I.cos (env "c" + env "d" * t) ^ (j - 1) * I.cos (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hS]
    have hAA : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ ht
    have hbb : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.cos (env "c" + env "d" * t) ^ (j - 1) = R
    generalize (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "b")⁻¹ = bi at hbb ⊢
    linear_combination (-((P * R) * bi)) * hAA + ((P * R) * I.cos (env "c" + env "d" * t) * Ai) * hbb

theorem rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.Holds .real :=
  rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.Holds .complex :=
  rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

/-- **4.7.9 #25** with `b ≠ 0`, `m > 0` and `n > 0`: `sin / (a + b sin) = 1/b - (a/b) / (a + b sin)`. -/
theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.conditions rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.result rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_n := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  rcases hk_p : I.toInt? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_p : env "p" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_n
    rw [h_n] at hg_n
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_n
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body → (env "a" + env "b" * I.sin (env "c" + env "d" * w)) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at h
    tauto
  have hD' : ∀ w, Defined I (Function.update env "x" w) rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body →
      Defined I (Function.update env "x" w) rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body := fun _ h => h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one, hA]
      exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩
    · filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one, hA]
      exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩
  · exact Eventually.of_forall fun w => by
      simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hb0]
  · simp only [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) ^ l * I.sin (env "c" + env "d" * t) ^ (j - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) ^ l * I.sin (env "c" + env "d" * t) ^ (j - 1) * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) ^ l * I.sin (env "c" + env "d" * t) ^ j * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.result) =
        fun w => 1 * (env "b")⁻¹ * Φ "I1" w + -1 * env "a" * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hS : I.sin (env "c" + env "d" * t) ^ j = I.sin (env "c" + env "d" * t) ^ (j - 1) * I.sin (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hS]
    have hAA : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ ht
    have hbb : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.sin (env "c" + env "d" * t) ^ (j - 1) = R
    generalize I.cos (env "c" + env "d" * t) ^ l = Q
    generalize (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "b")⁻¹ = bi at hbb ⊢
    linear_combination (-((P * Q * R) * bi)) * hAA + ((P * Q * R) * I.sin (env "c" + env "d" * t) * Ai) * hbb

theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real :=
  rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .complex :=
  rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.9 #11** with `b ≠ 0`, `a² - b² ≠ 0`, `m > 0` and `n > 1`: `cos² = 1 - sin²` splits `cos² / (a + b sin)`. -/
theorem rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    ReductionHolds I "x" rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate.conditions rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate.body rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate.result rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_n := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : 1 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_n
    rw [h_n] at hg_n
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_n
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 2) = some (j - 2) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -2) = some (j - 2) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate.body → (env "a" + env "b" * I.sin (env "c" + env "d" * w)) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, e1, e1', Toolkit.toInt_neg_one, hA]
      first | done | exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩ | exact fun h => absurd h (by omega) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one, hb0]
  · simp only [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) ^ (j - 2)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, e1, e1']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) ^ (j - 2) * I.sin (env "c" + env "d" * t)) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, e1, e1']
    have hΦ3' : HasDerivAt (Φ "I3") ((env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) ^ (j - 2) * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, hk_m, e1, e1', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) ^ j * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate, eval, hk_m, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate.result) =
        fun w => env "a" * (env "b" ^ 2)⁻¹ * Φ "I1" w + -1 * 1 * (env "b")⁻¹ * Φ "I2" w +
          -1 * (env "a" ^ 2 + -1 * env "b" ^ 2) * (env "b" ^ 2)⁻¹ * Φ "I3" w := by
      funext w
      simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    have hT : I.cos (env "c" + env "d" * t) ^ j = I.cos (env "c" + env "d" * t) ^ (j - 2) * I.cos (env "c" + env "d" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hT]
    have hAA : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ ht
    have hbb : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    have hb2 : env "b" ^ 2 * (env "b" ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hb0)
    have hpt := hp (env "c" + env "d" * t)
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.cos (env "c" + env "d" * t) ^ (j - 2) = R
    generalize (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "b")⁻¹ = bi at hbb ⊢
    generalize (env "b" ^ 2)⁻¹ = u2 at hb2 ⊢
    linear_combination (P * R) * (((1 - I.sin (env "c" + env "d" * t) ^ 2) * Ai + I.sin (env "c" + env "d" * t) * bi) * hb2 - u2 * (env "a" - env "b" * I.sin (env "c" + env "d" * t)) * hAA -
      I.sin (env "c" + env "d" * t) * env "b" * u2 * hbb - Ai * hpt)

theorem rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real :=
  rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.sin_sq_add_cos_sq

theorem rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .complex :=
  rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.sin_sq_add_cos_sq

/-- **4.7.9 #12** with `b ≠ 0`, `a² - b² ≠ 0`, `m > 0` and `n > 1`: `sin² = 1 - cos²` splits `sin² / (a + b cos)`. -/
theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    ReductionHolds I "x" rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.conditions rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.body rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.result rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_n := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : 1 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_n
    rw [h_n] at hg_n
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_n
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 2) = some (j - 2) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -2) = some (j - 2) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.body → (env "a" + env "b" * I.cos (env "c" + env "d" * w)) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, e1, e1', Toolkit.toInt_neg_one, hA]
      first | done | exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩ | exact fun h => absurd h (by omega) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one, hb0]
  · simp only [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ (j - 2)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, e1, e1']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ (j - 2) * I.cos (env "c" + env "d" * t)) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, e1, e1']
    have hΦ3' : HasDerivAt (Φ "I3") ((env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ (j - 2) * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, hk_m, e1, e1', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ j * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, eval, hk_m, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.result) =
        fun w => env "a" * (env "b" ^ 2)⁻¹ * Φ "I1" w + -1 * 1 * (env "b")⁻¹ * Φ "I2" w +
          -1 * (env "a" ^ 2 + -1 * env "b" ^ 2) * (env "b" ^ 2)⁻¹ * Φ "I3" w := by
      funext w
      simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    have hT : I.sin (env "c" + env "d" * t) ^ j = I.sin (env "c" + env "d" * t) ^ (j - 2) * I.sin (env "c" + env "d" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hT]
    have hAA : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ ht
    have hbb : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    have hb2 : env "b" ^ 2 * (env "b" ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hb0)
    have hpt := hp (env "c" + env "d" * t)
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.sin (env "c" + env "d" * t) ^ (j - 2) = R
    generalize (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "b")⁻¹ = bi at hbb ⊢
    generalize (env "b" ^ 2)⁻¹ = u2 at hb2 ⊢
    linear_combination (P * R) * (((1 - I.cos (env "c" + env "d" * t) ^ 2) * Ai + I.cos (env "c" + env "d" * t) * bi) * hb2 - u2 * (env "a" - env "b" * I.cos (env "c" + env "d" * t)) * hAA -
      I.cos (env "c" + env "d" * t) * env "b" * u2 * hbb - Ai * hpt)

theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.Holds .real :=
  rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.sin_sq_add_cos_sq

theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.Holds .complex :=
  rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.sin_sq_add_cos_sq

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.9 #16** with `a ≠ 0`, `m > 0` and `n > 0`: with `sin = tan cos`, `tan / (a + b cos) = tan/a - (b/a) sin / (a + b cos)`.** -/
theorem rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (htan : ∀ u : 𝕜, I.tanDefined u → I.tan u * I.cos u = I.sin u) :
    ReductionHolds I "x" rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.conditions rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.body rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.result rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.integrals := by
  intro env hc t hF
  have ha0 : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_m := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hp_m : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_m
    rw [h_m] at hg_m
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_m
    exact_mod_cast (hlt _ _).1 h'
  have hg_n := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hp_n : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_n
    rw [h_n] at hg_n
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_n
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at h0
  have htd : I.tanDefined (env "c" + env "d" * t) := by tauto
  have hA0 : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) ≠ 0 := by tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_m, hk_n, e1, e1', Toolkit.toInt_neg_one]
      first
        | done
        | exact hw.1
        | exact ⟨⟨hw.1.1, hw.1.2.1, fun h => absurd h (by omega)⟩, hw.2⟩
        | exact ⟨⟨hw.1.1.1, fun h => absurd h (by omega)⟩, hw.1.2.1, fun h => absurd h (by omega)⟩
        | exact ⟨⟨⟨hw.1.1.1, fun h => absurd h (by omega)⟩, hw.1.2.1, fun h => absurd h (by omega)⟩, hw.2⟩
  · exact Eventually.of_forall fun w => by simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, ha0]
  · simp only [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (((env "e" + (env "f" * t)) ^ k * I.tan (env "c" + (env "d" * t)) ^ j)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, e1, e1', Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((((env "e" + (env "f" * t)) ^ k * I.sin (env "c" + (env "d" * t))) * I.tan (env "c" + (env "d" * t)) ^ (j + ((-1) * 1))) * (env "a" + (env "b" * I.cos (env "c" + (env "d" * t))))⁻¹)) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, e1, e1', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.body = (((env "e" + (env "f" * t)) ^ k * I.tan (env "c" + (env "d" * t)) ^ j) * (env "a" + (env "b" * I.cos (env "c" + (env "d" * t))))⁻¹) := by
      simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, eval, hk_m, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.result) =
        fun w => (((1 * (env "a")⁻¹) * Φ "I1" w) + ((((-1) * env "b") * (env "a")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hs_j : I.tan (env "c" + env "d" * t) ^ j = I.tan (env "c" + env "d" * t) ^ (j - 1) * I.tan (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hs_j, show j + -1 * 1 = j - 1 by ring]

    have hts := htan _ htd
    have hAA : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ hA0
    have haa : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha0
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.tan (env "c" + env "d" * t) ^ (j - 1) = Tn1
    generalize (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "a")⁻¹ = ai at haa ⊢
    linear_combination (P * Tn1) * ((I.tan (env "c" + env "d" * t) * Ai) * haa - (I.tan (env "c" + env "d" * t) * ai) * hAA + (env "b" * ai * Ai) * hts)

theorem rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.Holds .real :=
  rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff (fun u hu => by
    show Real.tan u * Real.cos u = Real.sin u
    rw [Real.tan_eq_sin_div_cos]; exact div_mul_cancel₀ _ hu)

theorem rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.Holds .complex :=
  rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff (fun u hu => by
    show Complex.tan u * Complex.cos u = Complex.sin u
    rw [Complex.tan]; exact div_mul_cancel₀ _ hu)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.9 #17: splitting into two integrals. -/
theorem rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.conditions
      rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.body rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.result
      rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sec (c + d * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sec (c + d * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdftan := hb2.mono fun x h => fc.tan_of _ (fc.sec_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sec (c + d * t)) (n + 2) = P.pow (I.fn UnaryOperation.sec (c + d * t)) n *
    (I.fn UnaryOperation.sec (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.sec (c + d * t)) (n + 1) = P.pow (I.fn UnaryOperation.sec (c + d * t)) n *
    (I.fn UnaryOperation.sec (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow ((I.cos (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.cos (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.cos (c + d * t))⁻¹) n = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hz4 : a + b * sn1 = z4 at *
  field_simp
  subst hz1 hz4
  grind

theorem rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_real : rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.HoldsForAllExponents .real :=
  rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_complex : rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.HoldsForAllExponents .complex :=
  rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

/-- 4.7.9 #18: splitting into two integrals. -/
theorem rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.conditions
      rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.body rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.result
      rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csc (c + d * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csc (c + d * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hb2.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.csc (c + d * t)) (n + 2) = P.pow (I.fn UnaryOperation.csc (c + d * t)) n *
    (I.fn UnaryOperation.csc (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.csc (c + d * t)) (n + 1) = P.pow (I.fn UnaryOperation.csc (c + d * t)) n *
    (I.fn UnaryOperation.csc (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow ((I.sin (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.sin (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.sin (c + d * t))⁻¹) n = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hz4 : a + b * cs1 = z4 at *
  field_simp
  subst hz1 hz4
  grind

theorem rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_real : rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.HoldsForAllExponents .real :=
  rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_complex : rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion.HoldsForAllExponents .complex :=
  rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy.body
        rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.sin (c + d * x)) (e := (k2 : 𝕜)) (r := I.sin (c + d * x) ^ k2) k2
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hz1 : I.sin (c + d * x) ^ (k2 - 1) = I.sin (c + d * x) ^ k2 * (I.sin (c + d * x))⁻¹ :=
      zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.sin (c + d * x)) (e := (k2 : 𝕜) + -1 * 1) (r := I.sin
      (c + d * x) ^ k2 * (I.sin (c + d * x))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨hp1.1, hp3.1⟩, ⟨hp1.1, hp3.1⟩, H7⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.sin (c + d * x) = X1 at *
  generalize (e + f * x) ^ k1 = X2 at *
  generalize X1 ^ k2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real :=
    rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex :=
    rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy.conditions rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy.body
        rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy.result rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.cos (c + d * x)) (e := (k2 : 𝕜)) (r := I.cos (c + d * x) ^ k2) k2
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hz1 : I.cos (c + d * x) ^ (k2 - 1) = I.cos (c + d * x) ^ k2 * (I.cos (c + d * x))⁻¹ :=
      zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.cos (c + d * x)) (e := (k2 : 𝕜) + -1 * 1) (r := I.cos
      (c + d * x) ^ k2 * (I.cos (c + d * x))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨hp1.1, hp3.1⟩, ⟨hp1.1, hp3.1⟩, H7⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.cos (c + d * x) = X1 at *
  generalize (e + f * x) ^ k1 = X2 at *
  generalize X1 ^ k2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy_holds_real : rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .real :=
    rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy_holds_complex : rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .complex :=
    rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.body
        rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p,
      env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.cos (c + d * x)) (e := (k3 : 𝕜)) (r := I.cos (c + d * x) ^ k3) k3
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.sin (c + d * x)) (e := (k2 : 𝕜)) (r := I.sin (c + d * x) ^ k2) k2
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hz1 : I.sin (c + d * x) ^ (k2 - 1) = I.sin (c + d * x) ^ k2 * (I.sin (c + d * x))⁻¹ :=
      zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := I.sin (c + d * x)) (e := (k2 : 𝕜) + -1 * 1) (r := I.sin
      (c + d * x) ^ k2 * (I.sin (c + d * x))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp4.1⟩, ⟨⟨hp1.1, hp2.1⟩, hp4.1⟩, H8⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize X1 ^ k3 = X4 at *
  generalize X2 ^ k2 = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real :=
    rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex :=
    rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy.body
        rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, ⟨k2, rfl⟩, Hg1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k2 : 𝕜)) (r := (e + f * x) ^ k2) k2
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.cos (c + d * x)) (e := (k1 : 𝕜)) (r := I.cos (c + d * x) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hz1 : I.cos (c + d * x) ^ (k1 - 2) = I.cos (c + d * x) ^ k1 * (I.cos (c + d * x) ^ 2)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-2) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.cos (c + d * x)) (e := (k1 : 𝕜) + -1 * 2) (r := I.cos
      (c + d * x) ^ k1 * (I.cos (c + d * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨hp1.1, hp3.1⟩, ⟨hp1.1, hp3.1⟩, ⟨hp1.1, hp3.1⟩, H8⟩, ⟨⟨pow_ne_zero _ (H5), H5⟩,
      pow_ne_zero _ (H5)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(I.cos (c + d * x) ^ k1 * (e + f * x) ^ k2)) / (I.cos (c + d * x) ^ 2 *
      (a + b * I.sin (c + d * x)))) (L.fn.cos_sq_eq (c + d * x)) ?_
  have hx1 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.cos (c + d * x) = X1 at *
  generalize (e + f * x) ^ k2 = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize eD1 : a + b * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real :=
    rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex :=
    rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.conditions rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.body
        rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.result rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, ⟨k2, rfl⟩, Hg1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k2 : 𝕜)) (r := (e + f * x) ^ k2) k2
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.sin (c + d * x)) (e := (k1 : 𝕜)) (r := I.sin (c + d * x) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hz1 : I.sin (c + d * x) ^ (k1 - 2) = I.sin (c + d * x) ^ k1 * (I.sin (c + d * x) ^ 2)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-2) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.sin (c + d * x)) (e := (k1 : 𝕜) + -1 * 2) (r := I.sin
      (c + d * x) ^ k1 * (I.sin (c + d * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨hp1.1, hp3.1⟩, ⟨hp1.1, hp3.1⟩, ⟨hp1.1, hp3.1⟩, H8⟩, ⟨⟨pow_ne_zero _ (H5), H5⟩,
      pow_ne_zero _ (H5)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-((e + f * x) ^ k2 * I.sin (c + d * x) ^ k1)) / (I.sin (c + d * x) ^ 2 *
      (a + b * I.cos (c + d * x)))) (L.fn.cos_sq_eq (c + d * x)) ?_
  have hx1 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.sin (c + d * x) = X1 at *
  generalize (e + f * x) ^ k2 = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : a + b * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy_holds_real : rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .real :=
    rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy_holds_complex : rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .complex :=
    rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

/-- integration.rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9526
  description := "RUBI 4.7.9 #13"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:13" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#13"

theorem rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.conditions rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.body
    rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.result rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hkne : k ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, (intValue?_eq_some_iff _ _).1 hkk, hz] at h
  have hka : k < 1 → k < 0 := by omega
  have hkb : k + -1 < 0 → k < 0 := by omega
  have hkc : k + 1 < 0 → k < 0 := by omega
  have hkd : k ≤ 0 → k < 0 := by omega
  have hke : k < -1 → k < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.body →
      Real.cos (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
      (k < 0 → Real.tan (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hcw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hcw] at hDw ⊢
      try tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hcw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, hcw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cos (env "c" + env "d" * t))⁻¹ * (Real.tan (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, RealFunctions.sec]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cos (env "c" + env "d" * t))⁻¹ * (Real.tan (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.sec]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.tan (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hct, hDt, -, hkt⟩ := hD t hF.self_of_nhds
    have ek : (Real.tan (env "c" + env "d" * t)) ^ k =
        (Real.tan (env "c" + env "d" * t)) ^ (k - 1) * (Real.tan (env "c" + env "d" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Real.tan (env "c" + env "d" * t)) (k - 1) 1
        (by by_cases h : k < 0; exacts [Or.inl (hkt h), Or.inr (by omega)])
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.tan (env "c" + env "d" * t)) ^ (k - 1) = Q1
    simp only [Real.tan_eq_sin_div_cos]
    generalize hE : env "a" + env "b" * Real.sin (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

/-- integration.rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 10610
  description := "RUBI 4.7.9 #14"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:14" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#14"

theorem rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.conditions rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.body
    rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.result rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hkne : k ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, (intValue?_eq_some_iff _ _).1 hkk, hz] at h
  have hka : k < 1 → k < 0 := by omega
  have hkb : k + -1 < 0 → k < 0 := by omega
  have hkc : k + 1 < 0 → k < 0 := by omega
  have hkd : k ≤ 0 → k < 0 := by omega
  have hke : k < -1 → k < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.cos (env "c" + env "d" * w) ≠ 0 ∧
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
      (k < 0 → Real.cot (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hsw] at hDw ⊢
      try tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, hsw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sin (env "c" + env "d" * t))⁻¹ * (Real.cot (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sin (env "c" + env "d" * t))⁻¹ * (Real.cot (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cot (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt, -, hkt⟩ := hD t hF.self_of_nhds
    have ek : (Real.cot (env "c" + env "d" * t)) ^ k =
        (Real.cot (env "c" + env "d" * t)) ^ (k - 1) * (Real.cot (env "c" + env "d" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Real.cot (env "c" + env "d" * t)) (k - 1) 1
        (by by_cases h : k < 0; exacts [Or.inl (hkt h), Or.inr (by omega)])
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cot (env "c" + env "d" * t)) ^ (k - 1) = Q1
    simp only [Real.cot_eq_cos_div_sin]
    generalize hE : env "a" + env "b" * Real.cos (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy.body rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp3 := L.shift (v := I.tan (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.tan (c + d * x)) n * (I.tan (c + d * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, and_true]
  refine ⟨⟨⟨⟨H5, (L.fn.sec_of _ (L.fn.tan_ne _ H6))⟩, H6, hp3.1⟩, ⟨⟨H5, (L.fn.sec_of _ (L.fn.tan_ne _ H6))⟩, H6, hp3.1⟩, H8⟩, ⟨H4, H4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (e + f * x) m * P.pow (I.tan (c + d * x)) n)) / (I.tan (c + d * x) * (a + b * I.sin (c + d * x)))) (L.fn.tan_eq_sin_mul_sec (c + d * x)) ?_
  have hx1 : I.tan (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.tan (c + d * x) = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize I.fn .sec (c + d * x) = X5 at *
  generalize eD1 : a + b * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real := rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy.conditions rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy.body rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy.result rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp3 := L.shift (v := I.fn .cot (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.fn .cot (c + d * x)) n * (I.fn .cot (c + d * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, and_true]
  refine ⟨⟨⟨⟨H5, (L.fn.csc_of _ (L.fn.cot_ne _ H6))⟩, H6, hp3.1⟩, ⟨⟨H5, (L.fn.csc_of _ (L.fn.cot_ne _ H6))⟩, H6, hp3.1⟩, H8⟩, ⟨H4, H4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.fn .cot (c + d * x)) n * P.pow (e + f * x) m)) / (I.fn .cot (c + d * x) * (a + b * I.cos (c + d * x)))) (L.fn.cot_csc (c + d * x)) ?_
  have hx1 : I.fn .cot (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .cot (c + d * x) = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize I.fn .csc (c + d * x) = X5 at *
  generalize eD1 : a + b * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_real : rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .real := rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_complex : rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .complex := rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.body rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  have H3 := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp3 := L.shift (v := I.fn .csc (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.fn .csc (c + d * x)) n * (I.fn .csc (c + d * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, and_true]
  refine ⟨⟨⟨H5, H6, H7⟩, ⟨H5, H6, hp3.1⟩, H8⟩, ⟨H3, H3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (I.fn .csc (c + d * x)) n * P.pow (e + f * x) m * b) / (a * (a + b * I.sin (c + d * x)))) (L.fn.sin_csc (c + d * x)) ?_
  have hx1 : I.fn .csc (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .csc (c + d * x) = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize eD1 : a + b * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real := rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_complex_integer_exponents : rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy, rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_real_integer_exponents : rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy, rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy_holds_complex_integer_exponents : rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy, rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy_holds_real_integer_exponents : rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy, rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy_holds_complex_integer_exponents : rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy, rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy_holds_real_integer_exponents : rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy, rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion_holds_complex_integer_exponents : rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion, rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion, rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion_holds_complex_integer_exponents : rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion, rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate]) (by simp)
    rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion_holds_real_integer_exponents : rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion, rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate]) (by simp)
    rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy_holds_complex_integer_exponents : rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy, rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate]) (by simp)
    rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy_holds_real_integer_exponents : rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy, rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate]) (by simp)
    rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansion_holds_real_integer_exponents : rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansion, rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate]) (by simp)
    rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_complex_integer_exponents : rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy, rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_real_integer_exponents : rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy, rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents

