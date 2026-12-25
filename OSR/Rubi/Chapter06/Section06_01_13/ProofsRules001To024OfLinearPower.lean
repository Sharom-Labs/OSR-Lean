module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter06.Section06_01_13.StatedRules001To024
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.13: proofs (core v2 layout, docs/core-v2.md) -/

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9735
  description := "RUBI 6.1.13 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:10" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#10"

/-- integration.rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.gt (.var "m") (.int 1),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9801
  description := "RUBI 6.1.13 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:11" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#11"

/-- integration.rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.gt (.var "m") (.int 1),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9802
  description := "RUBI 6.1.13 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:12" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#12"

/-- integration.rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9803
  description := "RUBI 6.1.13 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:13" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#13"

/-- integration.rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9804
  description := "RUBI 6.1.13 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:14" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#14"

/-- integration.rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9805
  description := "RUBI 6.1.13 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:15" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#15"

/-- integration.rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9806
  description := "RUBI 6.1.13 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:16" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#16"

/-- integration.rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9807
  description := "RUBI 6.1.13 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:17" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#17"

/-- integration.rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9808
  description := "RUBI 6.1.13 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:18" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#18"

/-- integration.rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9809
  description := "RUBI 6.1.13 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:7" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#7"

/-- integration.rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9810
  description := "RUBI 6.1.13 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:8" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#8"

/-- integration.rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9811
  description := "RUBI 6.1.13 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:9" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#9"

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

theorem rubi06_01_13Rule001SinhOfQuadraticExpansion_holds_real_integer_exponents : rubi06_01_13Rule001SinhOfQuadraticExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule001SinhOfQuadraticExpansion.conditions rubi06_01_13Rule001SinhOfQuadraticExpansion.body rubi06_01_13Rule001SinhOfQuadraticExpansion.result rubi06_01_13Rule001SinhOfQuadraticExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule001SinhOfQuadraticExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_13Rule001SinhOfQuadraticExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_13Rule001SinhOfQuadraticExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_01_13Rule001SinhOfQuadraticExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_13Rule001SinhOfQuadraticExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_01_13Rule001SinhOfQuadraticExpansion_holds_complex_integer_exponents : rubi06_01_13Rule001SinhOfQuadraticExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule001SinhOfQuadraticExpansion.conditions rubi06_01_13Rule001SinhOfQuadraticExpansion.body rubi06_01_13Rule001SinhOfQuadraticExpansion.result rubi06_01_13Rule001SinhOfQuadraticExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule001SinhOfQuadraticExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_13Rule001SinhOfQuadraticExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_13Rule001SinhOfQuadraticExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_01_13Rule001SinhOfQuadraticExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_13Rule001SinhOfQuadraticExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_01_13Rule002CoshOfQuadraticExpansion_holds_real_integer_exponents : rubi06_01_13Rule002CoshOfQuadraticExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule002CoshOfQuadraticExpansion.conditions rubi06_01_13Rule002CoshOfQuadraticExpansion.body rubi06_01_13Rule002CoshOfQuadraticExpansion.result rubi06_01_13Rule002CoshOfQuadraticExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule002CoshOfQuadraticExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_13Rule002CoshOfQuadraticExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_13Rule002CoshOfQuadraticExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_01_13Rule002CoshOfQuadraticExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_13Rule002CoshOfQuadraticExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_01_13Rule002CoshOfQuadraticExpansion_holds_complex_integer_exponents : rubi06_01_13Rule002CoshOfQuadraticExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule002CoshOfQuadraticExpansion.conditions rubi06_01_13Rule002CoshOfQuadraticExpansion.body rubi06_01_13Rule002CoshOfQuadraticExpansion.result rubi06_01_13Rule002CoshOfQuadraticExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule002CoshOfQuadraticExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_13Rule002CoshOfQuadraticExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_13Rule002CoshOfQuadraticExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_01_13Rule002CoshOfQuadraticExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_13Rule002CoshOfQuadraticExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.conditions rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.body
    rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.result
  intro env hc t _
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" * env "e" + -1 * 2 * env "c" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz]
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.result) =
        fun w => env "e" * Real.cosh (env "a" + env "b" * w + env "c" * w ^ 2) *
          (2 * env "c")⁻¹ := by
      funext w; simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.body =
        (env "d" + env "e" * t) * Real.sinh (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two]
    rw [hfun, hE]
    refine ((((Real.hasDerivAt_cosh _).comp t (hasDerivAt_quadratic_trinomial _ _ _ t)).const_mul
      (env "e")).mul_const _).congr_deriv ?_
    generalize Real.sinh (env "a" + env "b" * t + env "c" * t ^ 2) = S
    field_simp
    linear_combination S * hrel

theorem rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.conditions rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.body
    rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.result
  intro env hc t _
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" * env "e" + -1 * 2 * env "c" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hcz]
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.result) =
        fun w => env "e" * Complex.cosh (env "a" + env "b" * w + env "c" * w ^ 2) *
          (2 * env "c")⁻¹ := by
      funext w; simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hE : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.body =
        (env "d" + env "e" * t) * Complex.sinh (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two]
    rw [hfun, hE]
    refine ((((Complex.hasDerivAt_cosh _).comp t (hasDerivAt_quadratic_trinomial _ _ _ t)).const_mul
      (env "e")).mul_const _).congr_deriv ?_
    generalize Complex.sinh (env "a" + env "b" * t + env "c" * t ^ 2) = S
    field_simp
    linear_combination S * hrel

theorem rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.conditions rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.body
    rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.result
  intro env hc t _
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" * env "e" + -1 * 2 * env "c" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz]
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.result) =
        fun w => env "e" * Real.sinh (env "a" + env "b" * w + env "c" * w ^ 2) *
          (2 * env "c")⁻¹ := by
      funext w; simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.body =
        (env "d" + env "e" * t) * Real.cosh (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two]
    rw [hfun, hE]
    refine ((((Real.hasDerivAt_sinh _).comp t (hasDerivAt_quadratic_trinomial _ _ _ t)).const_mul
      (env "e")).mul_const _).congr_deriv ?_
    generalize Real.cosh (env "a" + env "b" * t + env "c" * t ^ 2) = S
    field_simp
    linear_combination S * hrel

theorem rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.conditions rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.body
    rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.result
  intro env hc t _
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" * env "e" + -1 * 2 * env "c" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hcz]
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.result) =
        fun w => env "e" * Complex.sinh (env "a" + env "b" * w + env "c" * w ^ 2) *
          (2 * env "c")⁻¹ := by
      funext w; simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hE : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.body =
        (env "d" + env "e" * t) * Complex.cosh (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two]
    rw [hfun, hE]
    refine ((((Complex.hasDerivAt_sinh _).comp t (hasDerivAt_quadratic_trinomial _ _ _ t)).const_mul
      (env "e")).mul_const _).congr_deriv ?_
    generalize Complex.cosh (env "a" + env "b" * t + env "c" * t ^ 2) = S
    field_simp
    linear_combination S * hrel

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.body →
      True := by
    intro w h
    trivial
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h ⊢
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · simp only [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.result) = fun w => env "e" *
            Real.cosh (env "a" + env "b" * w + env "c" * w ^ 2) * (2 * env "c")⁻¹ +
            -((env "b" * env "e" - 2 * env "c" * env "d") * (2 * env "c")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hX := (Real.hasDerivAt_cosh _).comp t (hasDerivAt_quadratic_trinomial (env "a") (env "b") (env "c") t)
    refine (((hX.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    field_simp
    ring

theorem rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.body →
      True := by
    intro w h
    trivial
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h ⊢
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · simp only [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.result) = fun w => env "e" *
            Complex.cosh (env "a" + env "b" * w + env "c" * w ^ 2) * (2 * env "c")⁻¹ +
            -((env "b" * env "e" - 2 * env "c" * env "d") * (2 * env "c")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hX := (Complex.hasDerivAt_cosh _).comp t (hasDerivAt_quadratic_trinomial (env "a") (env "b") (env "c") t)
    refine (((hX.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    field_simp
    ring

theorem rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.body →
      True := by
    intro w h
    trivial
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h ⊢
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · simp only [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.result) = fun w => env "e" *
            Real.sinh (env "a" + env "b" * w + env "c" * w ^ 2) * (2 * env "c")⁻¹ +
            -((env "b" * env "e" - 2 * env "c" * env "d") * (2 * env "c")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hX := (Real.hasDerivAt_sinh _).comp t (hasDerivAt_quadratic_trinomial (env "a") (env "b") (env "c") t)
    refine (((hX.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    field_simp
    ring

theorem rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.body →
      True := by
    intro w h
    trivial
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h ⊢
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · simp only [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.result) = fun w => env "e" *
            Complex.sinh (env "a" + env "b" * w + env "c" * w ^ 2) * (2 * env "c")⁻¹ +
            -((env "b" * env "e" - 2 * env "c" * env "d") * (2 * env "c")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hX := (Complex.hasDerivAt_sinh _).comp t (hasDerivAt_quadratic_trinomial (env "a") (env "b") (env "c") t)
    refine (((hX.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hr1 : (env "b" * env "e") + (((-2) * env "c") * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
  have hn2_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emm2, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn2_0 hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 2) *
        Real.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emm2, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => ((((env "d" + (env "e" * w))) ^ (m + 1) *
            Real.sinh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) *
            ((env "e" * (env "m" + 1)))⁻¹) +
            (((-2) * env "c") * (((env "e") ^ 2 * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Real.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))).mul ((Real.hasDerivAt_sinh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((env "e" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn2_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m, e2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
      generalize Real.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Real.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      field_simp
      linear_combination (0) * hP +
          (C*env "d"^2*Pm + 2*C*env "d"*env "e"*Pm*t + C*env "e"^2*Pm*t^2) * hr1

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hr1 : (env "b" * env "e") + (((-2) * env "c") * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
  have hn2_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emm2, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn2_0 hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 2) *
        Complex.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emm2, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => ((((env "d" + (env "e" * w))) ^ (m + 1) *
            Complex.sinh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) *
            ((env "e" * (env "m" + 1)))⁻¹) +
            (((-2) * env "c") * (((env "e") ^ 2 * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Complex.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))).mul ((Complex.hasDerivAt_sinh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((env "e" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn2_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m, e2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
      generalize Complex.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Complex.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      field_simp
      linear_combination (0) * hP +
          (C*env "d"^2*Pm + 2*C*env "d"*env "e"*Pm*t + C*env "e"^2*Pm*t^2) * hr1

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hr1 : (env "b" * env "e") + (((-2) * env "c") * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hn2_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emm2, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn2_0 hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 2) *
        Real.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emm2, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => ((((env "d" + (env "e" * w))) ^ (m + 1) *
            Real.cosh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) *
            ((env "e" * (env "m" + 1)))⁻¹) +
            (((-2) * env "c") * (((env "e") ^ 2 * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Real.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))).mul ((Real.hasDerivAt_cosh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((env "e" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn2_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m, e2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
      generalize Real.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Real.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      field_simp
      linear_combination (0) * hP +
          (env "d"^2*Pm*S + 2*env "d"*env "e"*Pm*S*t + env "e"^2*Pm*S*t^2) * hr1

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hr1 : (env "b" * env "e") + (((-2) * env "c") * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hn2_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emm2, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn2_0 hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 2) *
        Complex.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emm2, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => ((((env "d" + (env "e" * w))) ^ (m + 1) *
            Complex.cosh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) *
            ((env "e" * (env "m" + 1)))⁻¹) +
            (((-2) * env "c") * (((env "e") ^ 2 * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Complex.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))).mul ((Complex.hasDerivAt_cosh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((env "e" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn2_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m, e2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
      generalize Complex.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Complex.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      field_simp
      linear_combination (0) * hP +
          (env "d"^2*Pm*S + 2*env "d"*env "e"*Pm*S*t + env "e"^2*Pm*S*t^2) * hr1

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hr1 : (env "b" * env "e") + (((-2) * env "c") * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc2 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
  have hn2_1 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emmm2, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m - 2) *
        Real.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emmm2, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => (((env "e" * ((env "d" + (env "e" * w))) ^ (m - 1)) *
            Real.cosh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) * ((2 * env "c"))⁻¹) +
            ((((-1) * (env "e") ^ 2) * (env "m" + (-1))) * ((2 * env "c"))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Real.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "e")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul ((Real.hasDerivAt_cosh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((2 * env "c"))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      show m - 1 - 1 = m -
          2 by ring]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "d" + (env "e" * t))) ^ (m - 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "d" + (env "e" * t))) ^ (m) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 2) = Pm
      generalize Real.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Real.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      field_simp
      linear_combination (0) * hP + (env "d"*Pm*S + env "e"*Pm*S*t) * hr1

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hr1 : (env "b" * env "e") + (((-2) * env "c") * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc2 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
  have hn2_1 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emmm2, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m - 2) *
        Complex.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emmm2, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => (((env "e" * ((env "d" + (env "e" * w))) ^ (m - 1)) *
            Complex.cosh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) *
            ((2 * env "c"))⁻¹) +
            ((((-1) * (env "e") ^ 2) * (env "m" + (-1))) * ((2 * env "c"))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Complex.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "e")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul ((Complex.hasDerivAt_cosh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((2 * env "c"))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      show m - 1 - 1 = m -
          2 by ring]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "d" + (env "e" * t))) ^ (m - 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "d" + (env "e" * t))) ^ (m) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 2) = Pm
      generalize Complex.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Complex.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      field_simp
      linear_combination (0) * hP + (env "d"*Pm*S + env "e"*Pm*S*t) * hr1

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hr1 : (env "b" * env "e") + (((-2) * env "c") * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc2 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hn2_1 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emmm2, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m - 2) *
        Real.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emmm2, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => (((env "e" * ((env "d" + (env "e" * w))) ^ (m - 1)) *
            Real.sinh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) * ((2 * env "c"))⁻¹) +
            ((((-1) * (env "e") ^ 2) * (env "m" + (-1))) * ((2 * env "c"))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Real.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "e")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul ((Real.hasDerivAt_sinh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((2 * env "c"))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      show m - 1 - 1 = m -
          2 by ring]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "d" + (env "e" * t))) ^ (m - 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "d" + (env "e" * t))) ^ (m) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 2) = Pm
      generalize Real.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Real.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      field_simp
      linear_combination (0) * hP + (C*env "d"*Pm + C*env "e"*Pm*t) * hr1

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hr1 : (env "b" * env "e") + (((-2) * env "c") * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc2 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hn2_1 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emmm2, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m - 2) *
        Complex.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emmm2, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => (((env "e" * ((env "d" + (env "e" * w))) ^ (m - 1)) *
            Complex.sinh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) *
            ((2 * env "c"))⁻¹) +
            ((((-1) * (env "e") ^ 2) * (env "m" + (-1))) * ((2 * env "c"))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Complex.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "e")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul ((Complex.hasDerivAt_sinh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((2 * env "c"))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      show m - 1 - 1 = m -
          2 by ring]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "d" + (env "e" * t))) ^ (m - 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "d" + (env "e" * t))) ^ (m) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 2) = Pm
      generalize Complex.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Complex.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      field_simp
      linear_combination (0) * hP + (C*env "d"*Pm + C*env "e"*Pm*t) * hr1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.conditions rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.body
    rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.result rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.integrals
  intro env hc t hF
  have hn1 : (env "b" * env "e") + (((-2) * env "c") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate])
  have hc2 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate])
  have hn2_1 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, emmm1, emmm2, Toolkit.intValue_real_two] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn1 hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hΦ'1 : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m - 1) *
        Real.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.1 using 1
      simp [eval, FieldInterpretation.real, emmm1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ'2 : HasDerivAt (Φ "I2") (((env "d" + (env "e" * t))) ^ (m - 2) *
        Real.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.2 using 1
      simp [eval, FieldInterpretation.real, emmm2, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.result) =
            fun w => (((env "e" * ((env "d" + (env "e" * w))) ^ (m - 1)) *
            Real.cosh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) * ((2 * env "c"))⁻¹) +
            (((-1) * ((env "b" * env "e") + (((-2) * env "c") * env "d"))) * ((2 * env "c"))⁻¹) *
            Φ "I1" w + ((((-1) * (env "e") ^ 2) * (env "m" + (-1))) * ((2 * env "c"))⁻¹) *
            Φ "I2" w := by
      funext w
      simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Real.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (env "e")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul ((Real.hasDerivAt_cosh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((2 * env "c"))⁻¹))).add (hΦ'1.const_mul _)).add (hΦ'2.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      show m - 1 - 1 = m -
          2 by ring]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "d" + (env "e" * t))) ^ (m - 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "d" + (env "e" * t))) ^ (m) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 2) = Pm
      generalize Real.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Real.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
      have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
      have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
      have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
      have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
      have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
      field_simp
      ring

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.conditions rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.body
    rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.result rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.integrals
  intro env hc t hF
  have hn1 : (env "b" * env "e") + (((-2) * env "c") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate])
  have hc2 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate])
  have hn2_1 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, emmm1, emmm2, Toolkit.intValue_complex_two] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn1 hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hΦ'1 : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m - 1) *
        Complex.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.1 using 1
      simp [eval, FieldInterpretation.complex, emmm1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ'2 : HasDerivAt (Φ "I2") (((env "d" + (env "e" * t))) ^ (m - 2) *
        Complex.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.2 using 1
      simp [eval, FieldInterpretation.complex, emmm2, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.result) =
            fun w => (((env "e" * ((env "d" + (env "e" * w))) ^ (m - 1)) *
            Complex.cosh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) *
            ((2 * env "c"))⁻¹) +
            (((-1) * ((env "b" * env "e") + (((-2) * env "c") * env "d"))) * ((2 * env "c"))⁻¹) *
            Φ "I1" w + ((((-1) * (env "e") ^ 2) * (env "m" + (-1))) * ((2 * env "c"))⁻¹) *
            Φ "I2" w := by
      funext w
      simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Complex.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (env "e")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul ((Complex.hasDerivAt_cosh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((2 * env "c"))⁻¹))).add (hΦ'1.const_mul _)).add (hΦ'2.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      show m - 1 - 1 = m -
          2 by ring]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "d" + (env "e" * t))) ^ (m - 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "d" + (env "e" * t))) ^ (m) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 2) = Pm
      generalize Complex.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Complex.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
      have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
      have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
      have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
      have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
      have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
      field_simp
      ring

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hn1 : (env "b" * env "e") + (((-2) * env "c") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hc2 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hn2_1 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, emmm1, emmm2, Toolkit.intValue_real_two] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn1 hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hΦ'1 : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m - 1) *
        Real.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.1 using 1
      simp [eval, FieldInterpretation.real, emmm1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ'2 : HasDerivAt (Φ "I2") (((env "d" + (env "e" * t))) ^ (m - 2) *
        Real.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.2 using 1
      simp [eval, FieldInterpretation.real, emmm2, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => (((env "e" * ((env "d" + (env "e" * w))) ^ (m - 1)) *
            Real.sinh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) * ((2 * env "c"))⁻¹) +
            (((-1) * ((env "b" * env "e") + (((-2) * env "c") * env "d"))) * ((2 * env "c"))⁻¹) *
            Φ "I1" w + ((((-1) * (env "e") ^ 2) * (env "m" + (-1))) * ((2 * env "c"))⁻¹) *
            Φ "I2" w := by
      funext w
      simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Real.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (env "e")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul ((Real.hasDerivAt_sinh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((2 * env "c"))⁻¹))).add (hΦ'1.const_mul _)).add (hΦ'2.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      show m - 1 - 1 = m -
          2 by ring]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "d" + (env "e" * t))) ^ (m - 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "d" + (env "e" * t))) ^ (m) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 2) = Pm
      generalize Real.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Real.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
      have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
      have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
      have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
      have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
      have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
      field_simp
      ring

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hn1 : (env "b" * env "e") + (((-2) * env "c") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hc2 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hn2_1 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, emmm1, emmm2, Toolkit.intValue_complex_two] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn1 hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hΦ'1 : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m - 1) *
        Complex.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.1 using 1
      simp [eval, FieldInterpretation.complex, emmm1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ'2 : HasDerivAt (Φ "I2") (((env "d" + (env "e" * t))) ^ (m - 2) *
        Complex.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.2 using 1
      simp [eval, FieldInterpretation.complex, emmm2, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => (((env "e" * ((env "d" + (env "e" * w))) ^ (m - 1)) *
            Complex.sinh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) *
            ((2 * env "c"))⁻¹) +
            (((-1) * ((env "b" * env "e") + (((-2) * env "c") * env "d"))) * ((2 * env "c"))⁻¹) *
            Φ "I1" w + ((((-1) * (env "e") ^ 2) * (env "m" + (-1))) * ((2 * env "c"))⁻¹) *
            Φ "I2" w := by
      funext w
      simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Complex.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (env "e")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul ((Complex.hasDerivAt_sinh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((2 * env "c"))⁻¹))).add (hΦ'1.const_mul _)).add (hΦ'2.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      show m - 1 - 1 = m -
          2 by ring]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "d" + (env "e" * t))) ^ (m - 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "d" + (env "e" * t))) ^ (m) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 2) = Pm
      generalize Complex.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Complex.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
      have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
      have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
      have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
      have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
      have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
      field_simp
      ring

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hn1 : (env "b" * env "e") + (((-2) * env "c") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
  have hn2_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, emm1, emm2, Toolkit.intValue_real_two] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn1 hn2_0 hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hΦ'1 : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 1) *
        Real.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.1 using 1
      simp [eval, FieldInterpretation.real, emm1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ'2 : HasDerivAt (Φ "I2") (((env "d" + (env "e" * t))) ^ (m + 2) *
        Real.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.2 using 1
      simp [eval, FieldInterpretation.real, emm2, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => ((((env "d" + (env "e" * w))) ^ (m + 1) *
            Real.sinh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) *
            ((env "e" * (env "m" + 1)))⁻¹) +
            (((-1) * ((env "b" * env "e") + (((-2) * env "c") * env "d"))) *
            (((env "e") ^ 2 * (env "m" + 1)))⁻¹) * Φ "I1" w +
            (((-2) * env "c") * (((env "e") ^ 2 * (env "m" + 1)))⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Real.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))).mul ((Real.hasDerivAt_sinh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((env "e" * (env "m" + 1)))⁻¹))).add (hΦ'1.const_mul _)).add (hΦ'2.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn2_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m, e2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
      generalize Real.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Real.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      field_simp
      ring

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hn1 : (env "b" * env "e") + (((-2) * env "c") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
  have hn2_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, emm1, emm2, Toolkit.intValue_complex_two] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn1 hn2_0 hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hΦ'1 : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 1) *
        Complex.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.1 using 1
      simp [eval, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ'2 : HasDerivAt (Φ "I2") (((env "d" + (env "e" * t))) ^ (m + 2) *
        Complex.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.2 using 1
      simp [eval, FieldInterpretation.complex, emm2, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => ((((env "d" + (env "e" * w))) ^ (m + 1) *
            Complex.sinh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) *
            ((env "e" * (env "m" + 1)))⁻¹) +
            (((-1) * ((env "b" * env "e") + (((-2) * env "c") * env "d"))) *
            (((env "e") ^ 2 * (env "m" + 1)))⁻¹) * Φ "I1" w +
            (((-2) * env "c") * (((env "e") ^ 2 * (env "m" + 1)))⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Complex.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))).mul ((Complex.hasDerivAt_sinh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((env "e" * (env "m" + 1)))⁻¹))).add (hΦ'1.const_mul _)).add (hΦ'2.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn2_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m, e2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
      generalize Complex.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Complex.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      field_simp
      ring

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hn1 : (env "b" * env "e") + (((-2) * env "c") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hn2_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, emm1, emm2, Toolkit.intValue_real_two] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn1 hn2_0 hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hΦ'1 : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 1) *
        Real.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.1 using 1
      simp [eval, FieldInterpretation.real, emm1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ'2 : HasDerivAt (Φ "I2") (((env "d" + (env "e" * t))) ^ (m + 2) *
        Real.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.2 using 1
      simp [eval, FieldInterpretation.real, emm2, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => ((((env "d" + (env "e" * w))) ^ (m + 1) *
            Real.cosh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) *
            ((env "e" * (env "m" + 1)))⁻¹) +
            (((-1) * ((env "b" * env "e") + (((-2) * env "c") * env "d"))) *
            (((env "e") ^ 2 * (env "m" + 1)))⁻¹) * Φ "I1" w +
            (((-2) * env "c") * (((env "e") ^ 2 * (env "m" + 1)))⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Real.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))).mul ((Real.hasDerivAt_cosh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((env "e" * (env "m" + 1)))⁻¹))).add (hΦ'1.const_mul _)).add (hΦ'2.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn2_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m, e2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
      generalize Real.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Real.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      field_simp
      ring

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hn1 : (env "b" * env "e") + (((-2) * env "c") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hn2_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, emm1, emm2, Toolkit.intValue_complex_two] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn1 hn2_0 hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hΦ'1 : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 1) *
        Complex.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.1 using 1
      simp [eval, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ'2 : HasDerivAt (Φ "I2") (((env "d" + (env "e" * t))) ^ (m + 2) *
        Complex.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.2 using 1
      simp [eval, FieldInterpretation.complex, emm2, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => ((((env "d" + (env "e" * w))) ^ (m + 1) *
            Complex.cosh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) *
            ((env "e" * (env "m" + 1)))⁻¹) +
            (((-1) * ((env "b" * env "e") + (((-2) * env "c") * env "d"))) *
            (((env "e") ^ 2 * (env "m" + 1)))⁻¹) * Φ "I1" w +
            (((-2) * env "c") * (((env "e") ^ 2 * (env "m" + 1)))⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Complex.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))).mul ((Complex.hasDerivAt_cosh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((env "e" * (env "m" + 1)))⁻¹))).add (hΦ'1.const_mul _)).add (hΦ'2.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn2_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m, e2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
      generalize Complex.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Complex.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      field_simp
      ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.1.13 #15: raising `m` by 2. -/
theorem rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.conditions
      rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result
      rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, he1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.sinh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real : rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex : rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.1.13 #16: raising `m` by 2. -/
theorem rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions
      rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result
      rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, he1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.cosh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real : rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex : rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.1.13 #11: lowering `m` by 2. -/
theorem rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.conditions
      rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result
      rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, he1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.cosh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real : rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex : rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.1.13 #12: lowering `m` by 2. -/
theorem rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions
      rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result
      rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, he1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.sinh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real : rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex : rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.1.13 #13: splitting into two integrals. -/
theorem rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.conditions
      rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.body rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.result
      rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.cosh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate_holds_real : rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate_holds_complex : rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.1.13 #14: splitting into two integrals. -/
theorem rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions
      rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result
      rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.sinh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.1.13 #17: splitting into two integrals. -/
theorem rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.conditions
      rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.body rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.result
      rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.sinh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real : rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex : rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.1.13 #18: splitting into two integrals. -/
theorem rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions
      rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result
      rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.cosh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real : rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex : rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.13 #19: rewriting as the same integral. -/
theorem rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated.conditions
      rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated.body rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated.result
      rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two] at *
  tauto

theorem rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated_holds_real : rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated_holds_complex : rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated.HoldsForAllExponents .complex :=
  rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.13 #20: rewriting as the same integral. -/
theorem rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated.conditions
      rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated.body rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated.result
      rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two] at *
  tauto

theorem rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated_holds_real : rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated_holds_complex : rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated.HoldsForAllExponents .complex :=
  rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi06_01_13Rule005PowerOfSinhOfQuadraticUnevaluated_holds_real : rubi06_01_13Rule005PowerOfSinhOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_13Rule005PowerOfSinhOfQuadraticUnevaluated_holds_complex : rubi06_01_13Rule005PowerOfSinhOfQuadraticUnevaluated.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_13Rule006PowerOfCoshOfQuadraticUnevaluated_holds_real : rubi06_01_13Rule006PowerOfCoshOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_13Rule006PowerOfCoshOfQuadraticUnevaluated_holds_complex : rubi06_01_13Rule006PowerOfCoshOfQuadraticUnevaluated.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_13Rule023LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated_holds_real : rubi06_01_13Rule023LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_13Rule023LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated_holds_complex : rubi06_01_13Rule023LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_13Rule024LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated_holds_real : rubi06_01_13Rule024LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_13Rule024LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated_holds_complex : rubi06_01_13Rule024LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy_holds_complex : rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy_holds_real : rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_complex : rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_real : rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction_holds_complex_integer_exponents : rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction, rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction_holds_complex : rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction, rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction_holds_real : rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction, rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction_holds_real_integer_exponents : rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction, rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_complex : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_real : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy_holds_complex : rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy_holds_real : rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_complex : rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_real : rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy_holds_complex : rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy_holds_real : rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_complex : rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_real : rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm_holds_complex_integer_exponents : rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm, rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm_holds_real_integer_exponents : rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm, rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm_holds_complex_integer_exponents : rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm, rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm_holds_real_integer_exponents : rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm, rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents
