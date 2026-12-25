module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules001To096
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9833
  description := "RUBI 6.7.9 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:1" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#1"

/-- integration.rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))),
    ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 9834
  description := "RUBI 6.7.9 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:10" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#10"

/-- integration.rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9835
  description := "RUBI 6.7.9 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:11" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#11"

/-- integration.rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9901
  description := "RUBI 6.7.9 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:12" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#12"

/-- integration.rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansion with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9902
  description := "RUBI 6.7.9 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:13" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#13"

/-- integration.rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9903
  description := "RUBI 6.7.9 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:14" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#14"

/-- integration.rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9904
  description := "RUBI 6.7.9 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:19" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#19"

/-- integration.rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9905
  description := "RUBI 6.7.9 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:2" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#2"

/-- integration.rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9906
  description := "RUBI 6.7.9 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:20" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#20"

/-- integration.rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9907
  description := "RUBI 6.7.9 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:23" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#23"

/-- integration.rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansion with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9908
  description := "RUBI 6.7.9 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:24" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#24"

/-- integration.rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9909
  description := "RUBI 6.7.9 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:25" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#25"

/-- integration.rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.int 2) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12024
  description := "RUBI 6.7.9 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:4" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#4"

/-- integration.rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansion with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))),
    ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 9921
  description := "RUBI 6.7.9 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:9" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_real_integer_exponents : rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.conditions rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.body rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.result rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : env "a" ^ 2 = env "b" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at h
    linear_combination h
  have hD0 : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n] at h
    first | tauto | (trace_state; sorry)
  have ha : env "a" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hb : env "b" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "a" = 0 := by nlinarith
    rw [this]; ring
  have hn1 : 1 < kn := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.real] at h
    exact_mod_cast h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    have hCne : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ kn - 2)
    have e1 : Real.sinh (env "c" + env "d" * t) ^ (kn - 2) = Real.sinh (env "c" + env "d" * t) ^ j := by rw [hj, zpow_natCast]
    have e2 : Real.sinh (env "c" + env "d" * t) ^ kn = Real.sinh (env "c" + env "d" * t) ^ j * Real.sinh (env "c" + env "d" * t) ^ 2 := by
      rw [show kn = ((j + 2 : ℕ) : ℤ) by omega, zpow_natCast, pow_add]
    rw [e1, e2]
    generalize Real.sinh (env "c" + env "d" * t) ^ j = P
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sinh (env "c" + env "d" * t) = S at *
    generalize Real.cosh (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (M*P*env "a"*env "b") * hrel + (C*M*P) * hab

theorem rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_complex_integer_exponents : rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.conditions rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.body rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.result rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.complex, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : env "a" ^ 2 = env "b" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, i2, im1] at h
    linear_combination h
  have hD0 : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.complex, i2, im1, hk_m, hk_n] at h
    first | tauto | (trace_state; sorry)
  have ha : env "a" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "b" = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [← hab]; ring)
    rw [this]; ring
  have hb : env "b" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "a" = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [hab]; ring)
    rw [this]; ring
  have hn1 : 1 < kn := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2 | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.complex, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Complex.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Complex.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ kn - 2)
    have e1 : Complex.sinh (env "c" + env "d" * t) ^ (kn - 2) = Complex.sinh (env "c" + env "d" * t) ^ j := by rw [hj, zpow_natCast]
    have e2 : Complex.sinh (env "c" + env "d" * t) ^ kn = Complex.sinh (env "c" + env "d" * t) ^ j * Complex.sinh (env "c" + env "d" * t) ^ 2 := by
      rw [show kn = ((j + 2 : ℕ) : ℤ) by omega, zpow_natCast, pow_add]
    rw [e1, e2]
    generalize Complex.sinh (env "c" + env "d" * t) ^ j = P
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Complex.sinh (env "c" + env "d" * t) = S at *
    generalize Complex.cosh (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (M*P*env "a"*env "b") * hrel + (C*M*P) * hab

theorem rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion_holds_real_integer_exponents : rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion.conditions rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion.body rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion.result rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : env "a" ^ 2 = env "b" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at h
    linear_combination h
  have hD0 : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n] at h
    first | tauto | (trace_state; sorry)
  have ha : env "a" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hb : env "b" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "a" = 0 := by nlinarith
    rw [this]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    have hCne : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hB : Real.sinh (env "c" + env "d" * t) ≠ 0 := by first | assumption | tauto | (intro h; simp_all) | (trace_state; sorry)
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ht ⊢
    generalize Real.sinh (env "c" + env "d" * t) ^ kn = P at *
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sinh (env "c" + env "d" * t) = S at *
    generalize Real.cosh (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (M*env "a"*env "b"/P) * hrel + (C*M/P) * hab

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.body →
      Real.sinh (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one, RealFunctions.csch] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, RealFunctions.csch, (hD w hw).1,
          Real.sinh_eq_zero.not.mp (hD w hw).1]
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, Toolkit.intValue_real_neg_one, RealFunctions.csch, (hD w hw).1,
          Real.sinh_eq_zero.not.mp (hD w hw).1] at h ⊢
      exact h
  · filter_upwards with w
    simp [rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, RealFunctions.csch]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.csch]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csch]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hZ0 : Real.sinh (env "c" + env "d" * t) ≠ 0 := (hD t hF.self_of_nhds).1
    have hD0 := (hD t hF.self_of_nhds).2
    have ek : ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ k =
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) := by
      rw [← zpow_add_one₀ (inv_ne_zero hZ0), sub_add_cancel]
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = Q1
    generalize Real.sinh (env "c" + env "d" * t) = z at hZ0 hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.conditions rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.body
    rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.result rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one, RealFunctions.sech] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, RealFunctions.sech]
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one, RealFunctions.sech] at h ⊢
      exact h
  · filter_upwards with w
    simp [rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, RealFunctions.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.sech]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one, RealFunctions.sech]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hZ0 : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hD0 := hD t hF.self_of_nhds
    have ek : ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ k =
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) := by
      rw [← zpow_add_one₀ (inv_ne_zero hZ0), sub_add_cancel]
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = Q1
    generalize Real.cosh (env "c" + env "d" * t) = z at hZ0 hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body → env "a" +
      env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1]
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one] at h ⊢
      exact h
  · filter_upwards with w
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hD0 := hD t hF.self_of_nhds
    have ek : (Real.sinh (env "c" + env "d" * t)) ^ k =
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) * (Real.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.sinh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    generalize Real.sinh (env "c" + env "d" * t) = z at hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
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
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body →
      env "a" + env "b" * Complex.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, hm0, hk0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, en1, hm0, hk1]
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, en1, hm0, hk1, Toolkit.intValue_complex_neg_one] at h ⊢
      exact h
  · filter_upwards with w
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hD0 := hD t hF.self_of_nhds
    have ek : (Complex.sinh (env "c" + env "d" * t)) ^ k =
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (Complex.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.sinh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    generalize Complex.sinh (env "c" + env "d" * t) = z at hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.conditions rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.body
    rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.result rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1]
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one] at h ⊢
      exact h
  · filter_upwards with w
    simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cosh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hD0 := hD t hF.self_of_nhds
    have ek : (Real.cosh (env "c" + env "d" * t)) ^ k =
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 1) * (Real.cosh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.cosh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cosh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    generalize Real.cosh (env "c" + env "d" * t) = z at hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.conditions rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.body
    rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.result rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate])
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
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.body →
      env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, hm0, hk0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, en1, hm0, hk1]
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, en1, hm0, hk1, Toolkit.intValue_complex_neg_one] at h ⊢
      exact h
  · filter_upwards with w
    simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.cosh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hD0 := hD t hF.self_of_nhds
    have ek : (Complex.cosh (env "c" + env "d" * t)) ^ k =
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1) *
        (Complex.cosh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.cosh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    generalize Complex.cosh (env "c" + env "d" * t) = z at hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.conditions rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.body
    rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.result rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0] at hDw ⊢
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.tanh (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        Real.sinh (env "c" + env "d" * t) * (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have ek : (Real.tanh (env "c" + env "d" * t)) ^ k =
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) * (Real.tanh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.tanh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    have hz0 : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.conditions rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.body
    rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.result rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate])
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
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.body →
      Complex.cosh (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, hm0, hk0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hcw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, hkk, hm0, hk0, hcw] at hDw ⊢
    · filter_upwards [hF] with w hw
      obtain ⟨hcw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, en1, hm0, hk1, Toolkit.intValue_complex_neg_one, hcw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.tanh (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        Complex.sinh (env "c" + env "d" * t) * (Complex.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hct, hDt⟩ := hD t hF.self_of_nhds
    have ek : (Complex.tanh (env "c" + env "d" * t)) ^ k =
        (Complex.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (Complex.tanh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.tanh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.tanh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    simp only [Complex.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.conditions rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.body
    rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.result rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one, RealFunctions.coth] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, RealFunctions.coth, huw] at hDw ⊢
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one, RealFunctions.coth, huw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, RealFunctions.coth]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        Real.cosh (env "c" + env "d" * t) * ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.coth]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one, RealFunctions.coth]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have ek : ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k =
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.tanh (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = Q1
    have hz0 : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hz1 : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body → env "a" +
      env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1] at hDw ⊢
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t))⁻¹ * (Real.tanh (env "c" + env "d" * t)) ^ (k - 1)) t :=
        by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, RealFunctions.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t))⁻¹ * (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.sech]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have ek : (Real.tanh (env "c" + env "d" * t)) ^ k =
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) * (Real.tanh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.tanh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    have hz0 : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.conditions rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.body
    rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.result rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one, RealFunctions.coth] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1, RealFunctions.coth, huw] at hDw ⊢
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one, RealFunctions.coth, huw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t))⁻¹ *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, RealFunctions.coth, RealFunctions.csch]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t))⁻¹ * ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.coth, RealFunctions.csch]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one, RealFunctions.coth]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have ek : ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k =
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.tanh (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = Q1
    have hz0 : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hz1 : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body → env "a" +
      env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkq, en1, hm0, hq0, hk1, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ q *
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ q * (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cosh (env "c" + env "d" * t)) ^ q *
        (Real.sinh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eB : (Real.sinh (env "c" + env "d" * t)) ^ (k) =
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) * (Real.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.sinh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cosh (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    have h'' : (0 : ℝ) < q := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body →
      env "a" + env "b" * Complex.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkk, hm0, hq0, hk0,
        Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, hkq, en1, hm0, hq0, hk1, Toolkit.intValue_complex_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.cosh (env "c" + env "d" * t)) ^ q *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, hkq, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.cosh (env "c" + env "d" * t)) ^ q *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, hkq, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.cosh (env "c" + env "d" * t)) ^ q *
        (Complex.sinh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkq, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eB : (Complex.sinh (env "c" + env "d" * t)) ^ (k) =
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (Complex.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.sinh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.cosh (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) = QB
    generalize hE : env "a" + env "b" * Complex.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.conditions rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.body
    rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.result rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkq, en1, hm0, hq0, hk1, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ q *
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ q * (Real.cosh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ q *
        (Real.cosh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eB : (Real.cosh (env "c" + env "d" * t)) ^ (k) =
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 1) * (Real.cosh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.cosh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sinh (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Real.cosh (env "c" + env "d" * t)) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.conditions rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.body
    rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.result rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    have h'' : (0 : ℝ) < q := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.body →
      env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkk, hm0, hq0, hk0,
        Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, hkq, en1, hm0, hq0, hk1, Toolkit.intValue_complex_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ q *
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, hkq, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ q *
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, hkq, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ q *
        (Complex.cosh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, eval, FieldInterpretation.complex, hkm, hkq, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eB : (Complex.cosh (env "c" + env "d" * t)) ^ (k) =
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1) *
        (Complex.cosh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.cosh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.sinh (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1) = QB
    generalize hE : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body → env "a" +
      env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkk, ep1, hm0, hk0, hq1, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (q - 1) *
        (Real.tanh (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, ep1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (q - 1) * (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, ep1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ q *
        (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eA : (Real.sinh (env "c" + env "d" * t)) ^ (q) =
        (Real.sinh (env "c" + env "d" * t)) ^ (q - 1) * (Real.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.sinh (env "c" + env "d" * t)) (q - 1) 1 (by omega)
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    rw [eA]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sinh (env "c" + env "d" * t)) ^ (q - 1) = QA
    generalize (Real.tanh (env "c" + env "d" * t)) ^ (k) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    have h'' : (0 : ℝ) < q := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body →
      Complex.cosh (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Complex.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkk, hm0, hq0, hk0,
        Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hchw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, hkk, ep1, hm0, hk0, hq1, Toolkit.intValue_complex_neg_one, hchw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (q - 1) *
        (Complex.tanh (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, hkk, ep1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (q - 1) *
        (Complex.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, hkk, ep1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ q *
        (Complex.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkq, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hcht, hDt⟩ := hD t hF.self_of_nhds
    have eA : (Complex.sinh (env "c" + env "d" * t)) ^ (q) =
        (Complex.sinh (env "c" + env "d" * t)) ^ (q - 1) *
        (Complex.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.sinh (env "c" + env "d" * t)) (q - 1) 1 (by omega)
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    rw [eA]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.sinh (env "c" + env "d" * t)) ^ (q - 1) = QA
    generalize (Complex.tanh (env "c" + env "d" * t)) ^ (k) = QB
    generalize hE : env "a" + env "b" * Complex.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.conditions rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.body
    rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.result rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 1 < k := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate])
    have h' : (1 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk2 : ¬ k - 2 < 0 := by omega
  have en2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.body → env "a" +
      env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en2, hm0, hk2, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 2)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en2]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 2) * Real.sinh (env "c" + env "d" * t)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en2]
    have hΦ3' : HasDerivAt (Φ "I3")
        ((env "e" + env "f" * t) ^ m * (Real.cosh (env "c" + env "d" * t)) ^ (k - 2) *
            (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.real, hkm, en2, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.result) = fun w => -(env "a" / env "b" ^ 2) * Φ "I1" w +
            Φ "I2" w / env "b" + (env "a" ^ 2 + env "b" ^ 2) / env "b" ^ 2 * Φ "I3" w := by
      funext w
      simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cosh (env "c" + env "d" * t)) ^ k *
            (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.div_const _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    have hDt := hD t hF.self_of_nhds
    have eX : (Real.cosh (env "c" + env "d" * t)) ^ k =
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 2) * (Real.cosh (env "c" + env "d" * t)) ^ 2 :=
        by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.cosh (env "c" + env "d" * t)) (k - 2) 2 (by omega)
      rwa [show k - 2 + ((2 : ℕ) : ℤ) = k by push_cast; ring] at this
    rw [eX, Real.cosh_sq]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cosh (env "c" + env "d" * t)) ^ (k - 2) = QA
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.conditions rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.body
    rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.result rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hkpos : 1 < k := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    have h'' : (1 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk2 : ¬ k - 2 < 0 := by omega
  have en2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.body →
      env "a" + env "b" * Complex.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, hm0, hk0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, en2, hm0, hk2, Toolkit.intValue_complex_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb]
  · simp only [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 2)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, en2]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 2) *
        Complex.sinh (env "c" + env "d" * t)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, en2]
    have hΦ3' : HasDerivAt (Φ "I3")
        ((env "e" + env "f" * t) ^ m * (Complex.cosh (env "c" + env "d" * t)) ^ (k - 2) *
            (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.complex, hkm, en2, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.result) = fun w => -(env "a" / env "b" ^ 2) * Φ "I1" w +
            Φ "I2" w / env "b" + (env "a" ^ 2 + env "b" ^ 2) / env "b" ^ 2 * Φ "I3" w := by
      funext w
      simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
      ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.cosh (env "c" + env "d" * t)) ^ k *
            (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.div_const _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    have hDt := hD t hF.self_of_nhds
    have eX : (Complex.cosh (env "c" + env "d" * t)) ^ k =
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 2) *
        (Complex.cosh (env "c" + env "d" * t)) ^ 2 := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.cosh (env "c" + env "d" * t)) (k - 2) 2 (by omega)
      rwa [show k - 2 + ((2 : ℕ) : ℤ) = k by push_cast; ring] at this
    rw [eX, Complex.cosh_sq]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.cosh (env "c" + env "d" * t)) ^ (k - 2) = QA
    generalize hE : env "a" + env "b" * Complex.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.conditions rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.body
    rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.result rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 1 < k := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate])
    have h' : (1 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk2 : ¬ k - 2 < 0 := by omega
  have en2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en2, hm0, hk2, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 2)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en2]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 2) * Real.cosh (env "c" + env "d" * t)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en2]
    have hΦ3' : HasDerivAt (Φ "I3")
        ((env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ (k - 2) *
            (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.real, hkm, en2, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.result) = fun w => -(env "a" / env "b" ^ 2) * Φ "I1" w +
            Φ "I2" w / env "b" + (env "a" ^ 2 - env "b" ^ 2) / env "b" ^ 2 * Φ "I3" w := by
      funext w
      simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ k *
            (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.div_const _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    have hDt := hD t hF.self_of_nhds
    have eX : (Real.sinh (env "c" + env "d" * t)) ^ k =
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 2) * (Real.sinh (env "c" + env "d" * t)) ^ 2 :=
        by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.sinh (env "c" + env "d" * t)) (k - 2) 2 (by omega)
      rwa [show k - 2 + ((2 : ℕ) : ℤ) = k by push_cast; ring] at this
    rw [eX, Real.sinh_sq]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sinh (env "c" + env "d" * t)) ^ (k - 2) = QA
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.conditions rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.body
    rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.result rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hkpos : 1 < k := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    have h'' : (1 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk2 : ¬ k - 2 < 0 := by omega
  have en2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.body →
      env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, hm0, hk0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, en2, hm0, hk2, Toolkit.intValue_complex_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb]
  · simp only [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, en2]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2) *
        Complex.cosh (env "c" + env "d" * t)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, en2]
    have hΦ3' : HasDerivAt (Φ "I3")
        ((env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2) *
            (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.complex, hkm, en2, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.result) = fun w => -(env "a" / env "b" ^ 2) * Φ "I1" w +
            Φ "I2" w / env "b" + (env "a" ^ 2 - env "b" ^ 2) / env "b" ^ 2 * Φ "I3" w := by
      funext w
      simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
      ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ k *
            (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.div_const _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    have hDt := hD t hF.self_of_nhds
    have eX : (Complex.sinh (env "c" + env "d" * t)) ^ k =
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2) *
        (Complex.sinh (env "c" + env "d" * t)) ^ 2 := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.sinh (env "c" + env "d" * t)) (k - 2) 2 (by omega)
      rwa [show k - 2 + ((2 : ℕ) : ℤ) = k by push_cast; ring] at this
    rw [eX, Complex.sinh_sq]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2) = QA
    generalize hE : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section06_07_09.real_cosh_eq_exp_add_inv (x : ℝ) : Real.cosh x = (Real.exp x + (Real.exp x)⁻¹) / 2 := by
  rw [Real.cosh_eq, Real.exp_neg]

theorem Section06_07_09.real_sinh_eq_exp_sub_inv (x : ℝ) : Real.sinh x = (Real.exp x - (Real.exp x)⁻¹) / 2 := by
  rw [Real.sinh_eq, Real.exp_neg]

theorem Section06_07_09.complex_cosh_eq_exp_add_inv (x : ℂ) : Complex.cosh x = (Complex.exp x + (Complex.exp x)⁻¹) / 2 := by
  rw [← Complex.exp_neg]; linear_combination (1 / 2 : ℂ) * Complex.two_cosh x

theorem Section06_07_09.complex_sinh_eq_exp_sub_inv (x : ℂ) : Complex.sinh x = (Complex.exp x - (Complex.exp x)⁻¹) / 2 := by
  rw [← Complex.exp_neg]; linear_combination (1 / 2 : ℂ) * Complex.two_sinh x

theorem rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.conditions rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.body
    rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.result rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.integrals
  intro env hc t hF
  have hab : env "a" ^ 2 - env "b" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1))
      (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  have hpm : env "a" = env "b" ∨ env "a" = -env "b" := by
    have : (env "a" - env "b") * (env "a" + env "b") = 0 := by linear_combination hab
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m")
    (.int 1))) (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate])
  have hb : env "b" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hm1 : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hm1' : ¬ m + 1 < 0 := by omega
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.body →
      env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hm0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  have hDE : ∀ w, env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 →
      env "a" + env "b" * Real.exp (env "c" + env "d" * w) ≠ 0 := by
    intro w hw h
    apply hw
    rcases hpm with ha | ha <;> rw [ha] at h ⊢
    · have h1 : Real.exp (env "c" + env "d" * w) = -1 :=
        mul_left_cancel₀ hb (show env "b" * Real.exp (env "c" + env "d" * w) = env "b" *
            (-1) by linear_combination h)
      rw [Section06_07_09.real_cosh_eq_exp_add_inv, h1]
      norm_num
    · have h1 : Real.exp (env "c" + env "d" * w) = 1 :=
        mul_left_cancel₀ hb (show env "b" * Real.exp (env "c" + env "d" * w) = env "b" *
            1 by linear_combination h)
      rw [Section06_07_09.real_cosh_eq_exp_add_inv, h1]
      norm_num
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hEw := hDE w (hD w hw)
    simp [Defined, eval, FieldInterpretation.real, hkm, hm0, Toolkit.intValue_real_neg_one, hEw]
  · filter_upwards with w
    simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, em1, hm1', hb, hf, hm1]
  · simp only [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m * Real.exp (env "c" + env "d" * t) *
        (env "a" + env "b" * Real.exp (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.result) = fun w => -(env "e" + env "f" * w) ^ (m + 1) *
        ((env "b")⁻¹ * (env "f")⁻¹ * (env "m" + 1)⁻¹) + 2 * Φ "I1" w := by
      funext w
      simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, em1, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * Real.sinh (env "c" + env "d" * t) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hPd : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
    have hPp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (Or.inr (by omega))) hPd
    refine ((hPp.neg.mul_const _).add (hΦ'.const_mul 2)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hDt := hD t hF.self_of_nhds
    have hEt := hDE t hDt
    rw [(intValue?_eq_some_iff _ _).1 hkm] at hm1 ⊢
    push_cast
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize hC : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Cz at hDt ⊢
    generalize hA : env "a" + env "b" * Real.exp (env "c" + env "d" * t) = Az at hEt ⊢
    field_simp
    rw [← hC, ← hA, Section06_07_09.real_sinh_eq_exp_sub_inv, Section06_07_09.real_cosh_eq_exp_add_inv]
    have hE := Real.exp_ne_zero (env "c" + env "d" * t)
    generalize Real.exp (env "c" + env "d" * t) = E at hE ⊢
    field_simp
    rcases hpm with ha | ha <;> rw [ha] <;> ring

theorem rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.conditions rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.body
    rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.result rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.integrals
  intro env hc t hF
  have hab : env "a" ^ 2 - env "b" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1))
      (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  have hpm : env "a" = env "b" ∨ env "a" = -env "b" := by
    have : (env "a" - env "b") * (env "a" + env "b") = 0 := by linear_combination hab
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m")
    (.int 1))) (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate])
  have hb : env "b" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hm1 : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hm1' : ¬ m + 1 < 0 := by omega
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.body →
      env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hm0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  have hDE : ∀ w, env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 →
      env "a" + env "b" * Complex.exp (env "c" + env "d" * w) ≠ 0 := by
    intro w hw h
    apply hw
    rcases hpm with ha | ha <;> rw [ha] at h ⊢
    · have h1 : Complex.exp (env "c" + env "d" * w) = -1 :=
        mul_left_cancel₀ hb (show env "b" * Complex.exp (env "c" + env "d" * w) = env "b" *
            (-1) by linear_combination h)
      rw [Section06_07_09.complex_cosh_eq_exp_add_inv, h1]
      norm_num
    · have h1 : Complex.exp (env "c" + env "d" * w) = 1 :=
        mul_left_cancel₀ hb (show env "b" * Complex.exp (env "c" + env "d" * w) = env "b" *
            1 by linear_combination h)
      rw [Section06_07_09.complex_cosh_eq_exp_add_inv, h1]
      norm_num
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hEw := hDE w (hD w hw)
    simp [Defined, eval, FieldInterpretation.complex, hkm, hm0, Toolkit.intValue_complex_neg_one, hEw]
  · filter_upwards with w
    simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, em1, hm1', hb, hf, hm1]
  · simp only [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        Complex.exp (env "c" + env "d" * t) *
        (env "a" + env "b" * Complex.exp (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.result) = fun w => -(env "e" + env "f" * w) ^ (m + 1) *
        ((env "b")⁻¹ * (env "f")⁻¹ * (env "m" + 1)⁻¹) + 2 * Φ "I1" w := by
      funext w
      simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, em1, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * Complex.sinh (env "c" + env "d" * t) *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    have hPd : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
    have hPp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (Or.inr (by omega))) hPd
    refine ((hPp.neg.mul_const _).add (hΦ'.const_mul 2)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hDt := hD t hF.self_of_nhds
    have hEt := hDE t hDt
    rw [(intValue?_eq_some_iff _ _).1 hkm] at hm1 ⊢
    push_cast
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize hC : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) = Cz at hDt ⊢
    generalize hA : env "a" + env "b" * Complex.exp (env "c" + env "d" * t) = Az at hEt ⊢
    field_simp
    rw [← hC, ← hA, Section06_07_09.complex_sinh_eq_exp_sub_inv, Section06_07_09.complex_cosh_eq_exp_add_inv]
    have hE := Complex.exp_ne_zero (env "c" + env "d" * t)
    generalize Complex.exp (env "c" + env "d" * t) = E at hE ⊢
    field_simp
    rcases hpm with ha | ha <;> rw [ha] <;> ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.9 #8: splitting into two integrals. -/
theorem rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.conditions
      rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.body rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.result
      rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, hl1, he1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (c + d * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (c + d * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.sinh (c + d * t)) n /
    (I.fn UnaryOperation.sinh (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 h2 hp1
  generalize P.pow (I.fn UnaryOperation.sinh (c + d * t)) (n + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (c + d * t)) n = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W3 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * ch1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_real : rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.HoldsForAllExponents .real :=
  rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_complex : rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion.HoldsForAllExponents .complex :=
  rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.7.9 #16: splitting into two integrals. -/
theorem rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion.conditions
      rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion.body rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion.result
      rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csch (c + d * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csch (c + d * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcoth := hb2.mono fun x h => fc.coth_of _ (fc.csch_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.csch (c + d * t)) (n + 2) = P.pow (I.fn UnaryOperation.csch (c + d * t)) n *
    (I.fn UnaryOperation.csch (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.csch (c + d * t)) (n + 1) = P.pow (I.fn UnaryOperation.csch (c + d * t)) n *
    (I.fn UnaryOperation.csch (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow ((I.fn UnaryOperation.sinh (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (c + d * t))⁻¹) n = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  have hb3_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hz5 : a + b * ch1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion_holds_real : rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion.HoldsForAllExponents .real :=
  rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion_holds_complex : rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion.HoldsForAllExponents .complex :=
  rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.9 #7: splitting into two integrals. -/
theorem rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion.conditions
      rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion.body rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion.result
      rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨hi1, hl1, he1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (c + d * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (c + d * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.cosh (c + d * t)) n /
    (I.fn UnaryOperation.cosh (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 h2 hp1
  generalize P.pow (I.fn UnaryOperation.cosh (c + d * t)) (n + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (c + d * t)) n = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W3 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * sh1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion_holds_complex : rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion.HoldsForAllExponents .complex :=
  rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.7.9 #15: splitting into two integrals. -/
theorem rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion.conditions
      rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion.body rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion.result
      rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sech_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sech (c + d * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sech (c + d * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdftanh := hbb.mono fun x h => fc.tanh_of _ (fc.sech_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sech (c + d * t)) (n + 2) = P.pow (I.fn UnaryOperation.sech (c + d * t)) n *
    (I.fn UnaryOperation.sech (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.sech (c + d * t)) (n + 1) = P.pow (I.fn UnaryOperation.sech (c + d * t)) n *
    (I.fn UnaryOperation.sech (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow ((I.fn UnaryOperation.cosh (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (c + d * t))⁻¹) n = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  have hbc_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hz5 : a + b * sh1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion_holds_complex : rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion.HoldsForAllExponents .complex :=
  rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopy_holds_complex_integer_exponents : rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate) rfl []
    (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopy, rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate]) (by simp)
    rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopy_holds_real_integer_exponents : rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate) rfl []
    (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopy, rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate]) (by simp)
    rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_complex_integer_exponents : rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion, rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_real_integer_exponents : rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion, rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopy_holds_complex_integer_exponents : rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate) rfl []
    (by simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopy, rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate]) (by simp)
    rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopy_holds_real_integer_exponents : rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate) rfl []
    (by simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopy, rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate]) (by simp)
    rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopy_holds_complex_integer_exponents : rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate) rfl []
    (by simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopy, rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate]) (by simp)
    rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopy_holds_real_integer_exponents : rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate) rfl []
    (by simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopy, rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate]) (by simp)
    rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopy_holds_complex_integer_exponents : rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate) rfl []
    (by simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopy, rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate]) (by simp)
    rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopy_holds_real_integer_exponents : rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate) rfl []
    (by simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopy, rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate]) (by simp)
    rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansion_holds_complex_integer_exponents : rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate) rfl []
    (by simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansion, rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate]) (by simp)
    rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansion_holds_real_integer_exponents : rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate) rfl []
    (by simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansion, rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate]) (by simp)
    rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopy_holds_complex_integer_exponents : rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate) rfl []
    (by simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopy, rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate]) (by simp)
    rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopy_holds_real_integer_exponents : rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate) rfl []
    (by simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopy, rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate]) (by simp)
    rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction_holds_complex_integer_exponents : rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction, rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h2 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction_holds_real_integer_exponents : rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction, rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h2 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansion_holds_complex_integer_exponents : rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansion, rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansion])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansion_holds_real_integer_exponents : rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansion, rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansion])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate_holds_real_integer_exponents
