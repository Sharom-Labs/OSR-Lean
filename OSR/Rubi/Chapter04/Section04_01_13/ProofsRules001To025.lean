module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter04.Section04_01_13.StatedRules001To028
public import OSR.Toolkit.Provenance
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.13: proofs (core v2 layout, docs/core-v2.md) -/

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

/-- rubi04_01_13Rule002CosOfQuadraticRewriting with NeQ[Multiply[4, c], 0] (numerically checked) -/
def rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 9036
  description := "rubi04_01_13Rule002CosOfQuadraticRewriting with NeQ[Multiply[4, c], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:2" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#2"

/-- rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked) -/
def rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9037
  description := "rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:16" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#16"

/-- rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy with NeQ[Multiply[2, c], 0] (numerically checked) -/
def rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9052
  description := "rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy with NeQ[Multiply[2, c], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:14" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#14"

/-- rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked) -/
def rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9053
  description := "rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:22" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#22"

/-- rubi04_01_13Rule001SinOfQuadraticRewriting with NeQ[Multiply[4, c], 0] (numerically checked) -/
def rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 9070
  description := "rubi04_01_13Rule001SinOfQuadraticRewriting with NeQ[Multiply[4, c], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:1" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#1"

/-- rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked) -/
def rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9071
  description := "rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:15" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#15"

/-- rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy with NeQ[Multiply[2, c], 0] (numerically checked) -/
def rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9085
  description := "rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy with NeQ[Multiply[2, c], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:20" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#20"

/-- rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction with NeQ[Multiply[2, c], 0] (numerically checked) -/
def rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9098
  description := "rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction with NeQ[Multiply[2, c], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:13" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#13"

/-- rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked) -/
def rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9099
  description := "rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:21" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#21"

/-- rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy with NeQ[Multiply[2, c], 0] (numerically checked) -/
def rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9117
  description := "rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy with NeQ[Multiply[2, c], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:19" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#19"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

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

/-- RUBI 4.1.13 #11 when 2 c ≠ 0 -/
def rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 7020
  description := "RUBI 4.1.13 #11 when 2 c ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:11" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#11"

/-- RUBI 4.1.13 #12 when 2 c ≠ 0 -/
def rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 7030
  description := "RUBI 4.1.13 #12 when 2 c ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:12" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.1.13 #11** with `2 c ≠ 0`. -/
theorem rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hcd : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivativeHoldsUnderConditions I "x" rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.conditions rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.body
      rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.result := by
  intro env hc t hF
  have hc2 : (2 : 𝕜) * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))
      (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0))
      (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hE : ∀ w, eval I (Function.update env "x" w) rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.result =
      -1 * env "e" * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) * (2 * env "c")⁻¹ := by
    intro w
    simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
  refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
  · simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hc2]
  · rw [show (fun w => eval I (Function.update env "x" w) rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.result) =
        fun w => -1 * env "e" * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) *
          (2 * env "c")⁻¹ from funext hE]
    have hq : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine ((((hcd _).comp t hq).const_mul (-1 * env "e")).mul_const _).congr_deriv ?_
    have hB : eval I (Function.update env "x" t) rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.body =
        (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate, eval, Toolkit.toInt_two]
    rw [hB, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hc0 : env "c" ≠ 0 := right_ne_zero_of_mul hc2
    have h20 : (2 : 𝕜) ≠ 0 := left_ne_zero_of_mul hc2
    generalize I.sin (env "a" + env "b" * t + env "c" * t ^ 2) = S
    field_simp
    linear_combination (-S) * heq

theorem rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.Holds .real :=
  rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.hasDerivAt_cos

theorem rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.Holds .complex :=
  rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.hasDerivAt_cos

/-- **4.1.13 #12** with `2 c ≠ 0`. -/
theorem rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) :
    AntiderivativeHoldsUnderConditions I "x" rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.conditions rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.body
      rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.result := by
  intro env hc t hF
  have hc2 : (2 : 𝕜) * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))
      (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0))
      (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hE : ∀ w, eval I (Function.update env "x" w) rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.result =
      env "e" * I.sin (env "a" + env "b" * w + env "c" * w ^ 2) * (2 * env "c")⁻¹ := by
    intro w
    simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
  refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
  · simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hc2]
  · rw [show (fun w => eval I (Function.update env "x" w) rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.result) =
        fun w => env "e" * I.sin (env "a" + env "b" * w + env "c" * w ^ 2) *
          (2 * env "c")⁻¹ from funext hE]
    have hq : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine ((((hs _).comp t hq).const_mul (env "e")).mul_const _).congr_deriv ?_
    have hB : eval I (Function.update env "x" t) rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.body =
        (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate, eval, Toolkit.toInt_two]
    rw [hB, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hc0 : env "c" ≠ 0 := right_ne_zero_of_mul hc2
    have h20 : (2 : 𝕜) ≠ 0 := left_ne_zero_of_mul hc2
    generalize I.cos (env "a" + env "b" * t + env "c" * t ^ 2) = S
    field_simp
    linear_combination (-S) * heq

theorem rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.Holds .real :=
  rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.hasDerivAt_sin

theorem rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.Holds .complex :=
  rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.hasDerivAt_sin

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

/-- **4.1.13 #1** with `4 c ≠ 0`: when `b² = 4 a c`, `(b + 2 c x)² / (4 c) = a + b x + c x²`. -/
theorem rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.conditions rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.body rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.result rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.integrals := by
  intro env hc t hF
  have h4c : 4 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hdisc : env "b" ^ 2 + -1 * 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have h4c' := h4c
  simp only [ne_eq, mul_eq_zero, not_or] at h4c'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact h4c' | simpa using h4c
  · exact Eventually.of_forall fun w => by simp [rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.result) = Φ "I1" := by
      funext w
      simp [rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    congr 1
    have hu : 4 * env "c" * (4 * env "c")⁻¹ = 1 := mul_inv_cancel₀ h4c
    rw [mul_inv] at hu
    linear_combination (4⁻¹ * (env "c")⁻¹) * hdisc + (env "a" + env "b" * t + env "c" * t ^ 2) * hu

theorem rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.Holds .real :=
  rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.Holds .complex :=
  rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **4.1.13 #2** with `4 c ≠ 0`: when `b² = 4 a c`, `(b + 2 c x)² / (4 c) = a + b x + c x²`. -/
theorem rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.conditions rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.body rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.result rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.integrals := by
  intro env hc t hF
  have h4c : 4 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hdisc : env "b" ^ 2 + -1 * 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have h4c' := h4c
  simp only [ne_eq, mul_eq_zero, not_or] at h4c'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact h4c' | simpa using h4c
  · exact Eventually.of_forall fun w => by simp [rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.result) = Φ "I1" := by
      funext w
      simp [rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    congr 1
    have hu : 4 * env "c" * (4 * env "c")⁻¹ = 1 := mul_inv_cancel₀ h4c
    rw [mul_inv] at hu
    linear_combination (4⁻¹ * (env "c")⁻¹) * hdisc + (env "a" + env "b" * t + env "c" * t ^ 2) * hu

theorem rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.Holds .real :=
  rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.Holds .complex :=
  rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **4.1.13 #13**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.conditions rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.body rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.result rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.integrals := by
  intro env hc t hF
  have hcnd : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hW : 2 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "m") (.int 1)) (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2, e2', Toolkit.toInt_two]
    first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      have hW' := hW
      simp only [ne_eq, mul_eq_zero, not_or] at hW'
      simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact hW' | exact fun h' => absurd h' (by omega) | exact ⟨fun h' => absurd h' (by omega), hW'⟩ | (trace_state; sorry)
  · simp only [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 2) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2, e2', Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.body = (env "d" + env "e" * t) ^ k * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u := (2 * env "c")⁻¹ with hu_def
    have hu : 2 * env "c" * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.result) =
        fun w => (-1 * env "e") * (env "d" + env "e" * w) ^ (k - 1) * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) * u + env "e" ^ 2 * (env "m" + -1 * 1) * u * Φ "I1" w := by
      funext w
      simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate, eval, assignmentWithIntegralValues, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hz : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k - 1 := Or.inr (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ hz) hlin).const_mul _).mul hCd).mul_const u |>.add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    rw [show k - 1 - 1 = k - 2 by ring]
    have hZ1 : (env "d" + env "e" * t) ^ (k - 1) = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hZ2 : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ (k - 2) = Z
    clear_value u
    simp only [h_m] at hu ⊢
    push_cast
    linear_combination (Z * (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) * ((env "d" + env "e" * t) * hu - u * hcnd)

theorem rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.Holds .real :=
  rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.Holds .complex :=
  rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.13 #14**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.conditions rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.body rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.result rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hcnd : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hW : 2 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "m") (.int 1)) (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2, e2', Toolkit.toInt_two]
    first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      have hW' := hW
      simp only [ne_eq, mul_eq_zero, not_or] at hW'
      simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact hW' | exact fun h' => absurd h' (by omega) | exact ⟨fun h' => absurd h' (by omega), hW'⟩ | (trace_state; sorry)
  · simp only [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 2) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2, e2', Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.body = (env "d" + env "e" * t) ^ k * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u := (2 * env "c")⁻¹ with hu_def
    have hu : 2 * env "c" * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.result) =
        fun w => env "e" * (env "d" + env "e" * w) ^ (k - 1) * I.sin (env "a" + env "b" * w + env "c" * w ^ 2) * u + -1 * env "e" ^ 2 * (env "m" + -1 * 1) * u * Φ "I1" w := by
      funext w
      simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hz : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k - 1 := Or.inr (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ hz) hlin).const_mul _).mul hSd).mul_const u |>.add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    rw [show k - 1 - 1 = k - 2 by ring]
    have hZ1 : (env "d" + env "e" * t) ^ (k - 1) = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hZ2 : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ (k - 2) = Z
    clear_value u
    simp only [h_m] at hu ⊢
    push_cast
    linear_combination (Z * (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) * ((env "d" + env "e" * t) * hu - u * hcnd)

theorem rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.Holds .real :=
  rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.Holds .complex :=
  rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.13 #19**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.conditions rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.result rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hW : 2 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "m") (.int 1)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e1', e2, e2', Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e1', e2, e2', Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      have hW' := hW
      simp only [ne_eq, mul_eq_zero, not_or] at hW'
      simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact hW' | exact fun h' => absurd h' (by omega) | exact ⟨fun h' => absurd h' (by omega), hW'⟩ | (trace_state; sorry)
  · simp only [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 1) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ1 using 1
      simp [eval, e1, e1', e2, e2', Toolkit.toInt_two]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t) ^ (k - 2) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, e1, e1', e2, e2', Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body = (env "d" + env "e" * t) ^ k * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u := (2 * env "c")⁻¹ with hu_def
    have hu : 2 * env "c" * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.result) =
        fun w => (-1 * env "e") * (env "d" + env "e" * w) ^ (k - 1) * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) * u + -1 * (env "b" * env "e" + -1 * 2 * env "c" * env "d") * u * Φ "I1" w + env "e" ^ 2 * (env "m" + -1 * 1) * u * Φ "I2" w := by
      funext w
      simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hz : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k - 1 := Or.inr (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ hz) hlin).const_mul _).mul hCd).mul_const u |>.add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    rw [show k - 1 - 1 = k - 2 by ring]
    have hZ1 : (env "d" + env "e" * t) ^ (k - 1) = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hZ2 : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ (k - 2) = Z
    clear_value u
    simp only [h_m] at hu ⊢
    push_cast
    linear_combination (Z * (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "d" + env "e" * t)) * hu

theorem rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.Holds .real :=
  rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.Holds .complex :=
  rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.13 #20**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.conditions rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.body rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.result rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hW : 2 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "m") (.int 1)) (by simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e1', e2, e2', Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e1', e2, e2', Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      have hW' := hW
      simp only [ne_eq, mul_eq_zero, not_or] at hW'
      simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact hW' | exact fun h' => absurd h' (by omega) | exact ⟨fun h' => absurd h' (by omega), hW'⟩ | (trace_state; sorry)
  · simp only [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 1) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ1 using 1
      simp [eval, e1, e1', e2, e2', Toolkit.toInt_two]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t) ^ (k - 2) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, e1, e1', e2, e2', Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.body = (env "d" + env "e" * t) ^ k * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u := (2 * env "c")⁻¹ with hu_def
    have hu : 2 * env "c" * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.result) =
        fun w => env "e" * (env "d" + env "e" * w) ^ (k - 1) * I.sin (env "a" + env "b" * w + env "c" * w ^ 2) * u + -1 * (env "b" * env "e" + -1 * 2 * env "c" * env "d") * u * Φ "I1" w + -1 * env "e" ^ 2 * (env "m" + -1 * 1) * u * Φ "I2" w := by
      funext w
      simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hz : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k - 1 := Or.inr (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ hz) hlin).const_mul _).mul hSd).mul_const u |>.add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    rw [show k - 1 - 1 = k - 2 by ring]
    have hZ1 : (env "d" + env "e" * t) ^ (k - 1) = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hZ2 : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ (k - 2) = Z
    clear_value u
    simp only [h_m] at hu ⊢
    push_cast
    linear_combination (Z * (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "d" + env "e" * t)) * hu

theorem rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.Holds .real :=
  rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.Holds .complex :=
  rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.13 #15**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.conditions rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.result rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hcnd : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hW1 : env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : env "e" ^ 2 * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e2, Toolkit.toInt_two]
    first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
    simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    exact ⟨fun h' => h (by omega), hW1'⟩
  · simp only [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 2) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ using 1
      simp [eval, e1, e2, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body = (env "d" + env "e" * t) ^ k * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u1 := (env "e" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "e" ^ 2 * (env "m" + 1))⁻¹ with hu2_def
    have hu1 : env "e" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hu2 : env "e" ^ 2 * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * I.sin (env "a" + env "b" * w + env "c" * w ^ 2) * u1 + (-1 * 2 * env "c") * u2 * Φ "I1" w := by
      funext w
      simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hD0 : (env "d" + env "e" * t) ≠ 0 := ht (by omega)
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)) hlin).mul hSd).mul_const u1 |>.add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hZ1 : (env "d" + env "e" * t) ^ (k + 1) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) := Toolkit.zpow_add_one_of _ _ (Or.inl hD0)
    have hZ2 : (env "d" + env "e" * t) ^ (k + 2) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) ^ 2 := by
      rw [zpow_add₀ hD0]; norm_cast
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ k = Y
    clear_value u1 u2
    simp only [h_m] at hu1 hu2 ⊢
    push_cast
    linear_combination (Y * (I.sin (env "a" + env "b" * t + env "c" * t ^ 2) + (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * env "e" * u2)) * hu1 + (-(Y * (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * u1)) * hu2 + (-(Y * (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * u2)) * hcnd

theorem rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.Holds .real :=
  rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.Holds .complex :=
  rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.13 #16**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.conditions rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.body rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.result rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.integrals := by
  intro env hc t hF
  have hcnd : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hW1 : env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : env "e" ^ 2 * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e2, Toolkit.toInt_two]
    first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
    simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    exact ⟨fun h' => h (by omega), hW1'⟩
  · simp only [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 2) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ using 1
      simp [eval, e1, e2, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.body = (env "d" + env "e" * t) ^ k * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u1 := (env "e" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "e" ^ 2 * (env "m" + 1))⁻¹ with hu2_def
    have hu1 : env "e" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hu2 : env "e" ^ 2 * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) * u1 + (2 * env "c") * u2 * Φ "I1" w := by
      funext w
      simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate, eval, assignmentWithIntegralValues, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hD0 : (env "d" + env "e" * t) ≠ 0 := ht (by omega)
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)) hlin).mul hCd).mul_const u1 |>.add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hZ1 : (env "d" + env "e" * t) ^ (k + 1) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) := Toolkit.zpow_add_one_of _ _ (Or.inl hD0)
    have hZ2 : (env "d" + env "e" * t) ^ (k + 2) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) ^ 2 := by
      rw [zpow_add₀ hD0]; norm_cast
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ k = Y
    clear_value u1 u2
    simp only [h_m] at hu1 hu2 ⊢
    push_cast
    linear_combination (Y * (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) - (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * env "e" * u2)) * hu1 + (Y * (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * u1) * hu2 + (Y * (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * u2) * hcnd

theorem rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.Holds .real :=
  rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.Holds .complex :=
  rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.13 #21**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.conditions rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.result rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : env "e" ^ 2 * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e2, Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e2, Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
    simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    exact ⟨fun h' => h (by omega), hW1'⟩
  · simp only [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 1) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ1 using 1
      simp [eval, e1, e2, Toolkit.toInt_two]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t) ^ (k + 2) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, e1, e2, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body = (env "d" + env "e" * t) ^ k * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u1 := (env "e" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "e" ^ 2 * (env "m" + 1))⁻¹ with hu2_def
    have hu1 : env "e" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hu2 : env "e" ^ 2 * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * I.sin (env "a" + env "b" * w + env "c" * w ^ 2) * u1 + -1 * (env "b" * env "e" + -1 * 2 * env "c" * env "d") * u2 * Φ "I1" w + -1 * 2 * env "c" * u2 * Φ "I2" w := by
      funext w
      simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hD0 : (env "d" + env "e" * t) ≠ 0 := ht (by omega)
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)) hlin).mul hSd).mul_const u1 |>.add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hZ1 : (env "d" + env "e" * t) ^ (k + 1) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) := Toolkit.zpow_add_one_of _ _ (Or.inl hD0)
    have hZ2 : (env "d" + env "e" * t) ^ (k + 2) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) ^ 2 := by
      rw [zpow_add₀ hD0]; norm_cast
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ k = Y
    clear_value u1 u2
    simp only [h_m] at hu1 hu2 ⊢
    push_cast
    linear_combination (Y * (I.sin (env "a" + env "b" * t + env "c" * t ^ 2) + (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * env "e" * u2)) * hu1 + (-(Y * (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * u1)) * hu2

theorem rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.Holds .real :=
  rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.Holds .complex :=
  rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.13 #22**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.conditions rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.body rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.result rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : env "e" ^ 2 * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e2, Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e2, Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
    simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    exact ⟨fun h' => h (by omega), hW1'⟩
  · simp only [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 1) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ1 using 1
      simp [eval, e1, e2, Toolkit.toInt_two]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t) ^ (k + 2) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, e1, e2, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.body = (env "d" + env "e" * t) ^ k * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u1 := (env "e" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "e" ^ 2 * (env "m" + 1))⁻¹ with hu2_def
    have hu1 : env "e" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hu2 : env "e" ^ 2 * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) * u1 + (env "b" * env "e" + -1 * 2 * env "c" * env "d") * u2 * Φ "I1" w + 2 * env "c" * u2 * Φ "I2" w := by
      funext w
      simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate, eval, assignmentWithIntegralValues, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hD0 : (env "d" + env "e" * t) ≠ 0 := ht (by omega)
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)) hlin).mul hCd).mul_const u1 |>.add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hZ1 : (env "d" + env "e" * t) ^ (k + 1) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) := Toolkit.zpow_add_one_of _ _ (Or.inl hD0)
    have hZ2 : (env "d" + env "e" * t) ^ (k + 2) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) ^ 2 := by
      rw [zpow_add₀ hD0]; norm_cast
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ k = Y
    clear_value u1 u2
    simp only [h_m] at hu1 hu2 ⊢
    push_cast
    linear_combination (Y * (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) - (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * env "e" * u2)) * hu1 + (Y * (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * u1) * hu2

theorem rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.Holds .real :=
  rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.Holds .complex :=
  rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section04_01_13.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- ∫ (d + e x) sin(a + b x + c x^2), when 2 c ≠ 0 -/
def rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9121
  description := "∫ (d + e x) sin(a + b x + c x^2), when 2 c ≠ 0"
  provenance := Section04_01_13.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:17" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#17"

/-- ∫ (d + e x) cos(a + b x + c x^2), when 2 c ≠ 0 -/
def rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9122
  description := "∫ (d + e x) cos(a + b x + c x^2), when 2 c ≠ 0"
  provenance := Section04_01_13.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:18" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#18"

/-- Complete the square in sin(a + b x + c x^2), when 4 c ≠ 0 -/
def rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:3"
  shape := .antiderivRec; x := "x"
  body := (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))) (.var "I2")))
  integrals := [("I1", .app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))), ("I2", .app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 9123
  description := "Complete the square in sin(a + b x + c x^2), when 4 c ≠ 0"
  provenance := Section04_01_13.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:3" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#3"

/-- Complete the square in cos(a + b x + c x^2), when 4 c ≠ 0 -/
def rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:4"
  shape := .antiderivRec; x := "x"
  body := (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) (.var "I1")) (.app2 .mul (.app1 .sin (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) (.var "I2")))
  integrals := [("I1", .app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))), ("I2", .app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 9124
  description := "Complete the square in cos(a + b x + c x^2), when 4 c ≠ 0"
  provenance := Section04_01_13.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:4" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#4"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.conditions rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.body rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.result rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢ <;>
    first | exact hw | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hQd : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2) (env "b" * 1 + env "c" * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (((hasDerivAt_id' t).const_mul _).const_add _).add ((hasDerivAt_pow 2 t).const_mul _)
    have hT := HasDerivAt.comp t (hcs _) hQd
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.result) =
        fun w => (((((-1) * env "e") * I.cos ((env "a" + (env "b" * w)) + (env "c" * w ^ 2))) * (2 * env "c")⁻¹) + (((((2 * env "c") * env "d") + (((-1) * env "b") * env "e")) * (2 * env "c")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine (((hT.const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    try simp only [Function.comp_def]
    simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    first | (field_simp; ring) | (trace_state; sorry)

theorem rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.conditions rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.body rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.result rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢ <;>
    first | exact hw | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hQd : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2) (env "b" * 1 + env "c" * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (((hasDerivAt_id' t).const_mul _).const_add _).add ((hasDerivAt_pow 2 t).const_mul _)
    have hT := HasDerivAt.comp t (hs _) hQd
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.result) =
        fun w => (((env "e" * I.sin ((env "a" + (env "b" * w)) + (env "c" * w ^ 2))) * (2 * env "c")⁻¹) + (((((2 * env "c") * env "d") + (((-1) * env "b") * env "e")) * (2 * env "c")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine (((hT.const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    try simp only [Function.comp_def]
    simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    first | (field_simp; ring) | (trace_state; sorry)

theorem rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) [CharZero 𝕜]
    (hsub : ∀ u v : 𝕜, I.sin (u - v) = I.sin u * I.cos v - I.cos u * I.sin v)
    (hcsub : ∀ u v : 𝕜, I.cos (u - v) = I.cos u * I.cos v + I.sin u * I.sin v) :
    ReductionHolds I "x" rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.conditions rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.body rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.result rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢ <;> first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.result) =
        fun w => ((I.cos ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) * Φ "I1" w) + (((-1) * I.sin ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹)) * Φ "I2" w)) := by
      funext w
      simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have e1 : eval I (Function.update env "x" t) (.app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) = I.sin ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) := by simp [eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have e2 : eval I (Function.update env "x" t) (.app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) = I.cos ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) := by simp [eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have e3 : eval I (Function.update env "x" t) rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.body = I.sin ((env "a" + (env "b" * t)) + (env "c" * t ^ 2)) := by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hq : ((env "a" + (env "b" * t)) + (env "c" * t ^ 2)) = ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) - ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) := by field_simp; ring
    first | (rw [e1, e2, e3, hq, hsub]; ring) | (trace_state; sorry)

theorem rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) [CharZero 𝕜]
    (hsub : ∀ u v : 𝕜, I.sin (u - v) = I.sin u * I.cos v - I.cos u * I.sin v)
    (hcsub : ∀ u v : 𝕜, I.cos (u - v) = I.cos u * I.cos v + I.sin u * I.sin v) :
    ReductionHolds I "x" rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.conditions rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.body rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.result rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢ <;> first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.result) =
        fun w => ((I.cos ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) * Φ "I1" w) + (I.sin ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have e1 : eval I (Function.update env "x" t) (.app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) = I.cos ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) := by simp [eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have e2 : eval I (Function.update env "x" t) (.app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) = I.sin ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) := by simp [eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have e3 : eval I (Function.update env "x" t) rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.body = I.cos ((env "a" + (env "b" * t)) + (env "c" * t ^ 2)) := by simp [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hq : ((env "a" + (env "b" * t)) + (env "c" * t ^ 2)) = ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) - ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) := by field_simp; ring
    first | (rw [e1, e2, e3, hq, hcsub]; ring) | (trace_state; sorry)

theorem rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.Holds .real := rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.Holds .complex := rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.hasDerivAt_sin Complex.hasDerivAt_cos

theorem rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.Holds .real := rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.Holds .complex := rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.hasDerivAt_sin Complex.hasDerivAt_cos

theorem rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.Holds .real := rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.sin_sub Real.cos_sub

theorem rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.Holds .complex := rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.sin_sub Complex.cos_sub

theorem rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.Holds .real := rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.sin_sub Real.cos_sub

theorem rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.Holds .complex := rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.sin_sub Complex.cos_sub

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.13 #25: rewriting as the same integral. -/
theorem rubi04_01_13Rule025LinearPowerTimesPowerOfSinOfQuadraticUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_13Rule025LinearPowerTimesPowerOfSinOfQuadraticUnevaluated.conditions
      rubi04_01_13Rule025LinearPowerTimesPowerOfSinOfQuadraticUnevaluated.body rubi04_01_13Rule025LinearPowerTimesPowerOfSinOfQuadraticUnevaluated.result
      rubi04_01_13Rule025LinearPowerTimesPowerOfSinOfQuadraticUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_13Rule025LinearPowerTimesPowerOfSinOfQuadraticUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_13Rule025LinearPowerTimesPowerOfSinOfQuadraticUnevaluated_holds_real : rubi04_01_13Rule025LinearPowerTimesPowerOfSinOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_13Rule025LinearPowerTimesPowerOfSinOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_13Rule025LinearPowerTimesPowerOfSinOfQuadraticUnevaluated_holds_complex : rubi04_01_13Rule025LinearPowerTimesPowerOfSinOfQuadraticUnevaluated.HoldsForAllExponents .complex :=
  rubi04_01_13Rule025LinearPowerTimesPowerOfSinOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.13 #13: lowering `m` by 2. -/
theorem rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.conditions
      rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.body rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.result
      rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate_holds_real : rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate_holds_complex : rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.13 #14: lowering `m` by 2. -/
theorem rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.conditions
      rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.body rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.result
      rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.sin _)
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
  clear hb1 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_real : rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_complex : rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.13 #19: splitting into two integrals. -/
theorem rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.conditions
      rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.result
      rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.13 #20: splitting into two integrals. -/
theorem rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.conditions
      rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.body rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.result
      rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.sin _)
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
  clear hb1 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_real : rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_complex : rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.13 #15: raising `m` by 2. -/
theorem rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.conditions
      rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.result
      rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, ⟨hn1, hn2⟩, hn3, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.sin _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real : rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex : rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.13 #16: raising `m` by 2. -/
theorem rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.conditions
      rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.body rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.result
      rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, ⟨hn1, hn2⟩, hn3, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_real : rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_complex : rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 4.1.13 #21: splitting into two integrals. -/
theorem rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.conditions
      rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.result
      rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.sin _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real : rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex : rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 4.1.13 #22: splitting into two integrals. -/
theorem rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.conditions
      rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.body rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.result
      rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_real : rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_complex : rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_13Rule007PowerOfSinOfQuadraticUnevaluated_holds_real : rubi04_01_13Rule007PowerOfSinOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule007PowerOfSinOfQuadraticUnevaluated_holds_complex : rubi04_01_13Rule007PowerOfSinOfQuadraticUnevaluated.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule008PowerOfCosOfQuadraticUnevaluated_holds_real : rubi04_01_13Rule008PowerOfCosOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule008PowerOfCosOfQuadraticUnevaluated_holds_complex : rubi04_01_13Rule008PowerOfCosOfQuadraticUnevaluated.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule009PowerOfSinOfQuadraticUnevaluated_holds_real : rubi04_01_13Rule009PowerOfSinOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule009PowerOfSinOfQuadraticUnevaluated_holds_complex : rubi04_01_13Rule009PowerOfSinOfQuadraticUnevaluated.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule010PowerOfCosOfQuadraticUnevaluated_holds_real : rubi04_01_13Rule010PowerOfCosOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule010PowerOfCosOfQuadraticUnevaluated_holds_complex : rubi04_01_13Rule010PowerOfCosOfQuadraticUnevaluated.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_13Rule004CosOfQuadraticExpansion_holds_complex_integer_exponents : rubi04_01_13Rule004CosOfQuadraticExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule004CosOfQuadraticExpansion, rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule004CosOfQuadraticExpansion, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule004CosOfQuadraticExpansion, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule004CosOfQuadraticExpansion_holds_real_integer_exponents : rubi04_01_13Rule004CosOfQuadraticExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule004CosOfQuadraticExpansion, rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule004CosOfQuadraticExpansion, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule004CosOfQuadraticExpansion, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction_holds_complex_integer_exponents : rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction, rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction_holds_real_integer_exponents : rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction, rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction_holds_complex_integer_exponents : rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction, rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction_holds_real_integer_exponents : rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction, rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule001SinOfQuadraticRewriting_holds_complex_integer_exponents : rubi04_01_13Rule001SinOfQuadraticRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule001SinOfQuadraticRewriting, rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule001SinOfQuadraticRewriting])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule001SinOfQuadraticRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule001SinOfQuadraticRewriting_holds_real_integer_exponents : rubi04_01_13Rule001SinOfQuadraticRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule001SinOfQuadraticRewriting, rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule001SinOfQuadraticRewriting])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule001SinOfQuadraticRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm_holds_complex_integer_exponents : rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm, rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm_holds_real_integer_exponents : rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm, rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm_holds_complex_integer_exponents : rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm, rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm_holds_real_integer_exponents : rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm, rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction_holds_complex_integer_exponents : rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction, rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction_holds_complex : rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction, rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction_holds_real : rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction, rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction_holds_real_integer_exponents : rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction, rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy, rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy_holds_complex : rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy, rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy_holds_real : rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy, rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy, rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy_holds_complex : rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy_holds_real : rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction_holds_complex_integer_exponents : rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction, rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction_holds_complex : rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction, rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction_holds_real : rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction, rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction_holds_real_integer_exponents : rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction, rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy_holds_complex : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy_holds_real : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule002CosOfQuadraticRewriting_holds_complex_integer_exponents : rubi04_01_13Rule002CosOfQuadraticRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule002CosOfQuadraticRewriting, rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule002CosOfQuadraticRewriting])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule002CosOfQuadraticRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule002CosOfQuadraticRewriting_holds_real_integer_exponents : rubi04_01_13Rule002CosOfQuadraticRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule002CosOfQuadraticRewriting, rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule002CosOfQuadraticRewriting])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule002CosOfQuadraticRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy, rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy_holds_complex : rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy, rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy_holds_real : rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy, rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy, rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule020LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy_holds_complex : rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy_holds_real : rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule021LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction_holds_complex_integer_exponents : rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction, rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction_holds_complex : rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction, rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction_holds_real : rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction, rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction_holds_real_integer_exponents : rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction, rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule022LinearPowerTimesCosOfQuadraticReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule003SinOfQuadraticExpansionListCopy_holds_complex_integer_exponents : rubi04_01_13Rule003SinOfQuadraticExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopy, rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopy, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopy, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule003SinOfQuadraticExpansionListCopy_holds_real_integer_exponents : rubi04_01_13Rule003SinOfQuadraticExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopy, rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopy, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopy, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate_holds_real_integer_exponents
