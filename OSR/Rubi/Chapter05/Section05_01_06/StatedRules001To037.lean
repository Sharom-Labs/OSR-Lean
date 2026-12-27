module

public import OSR.HeadSemantics
public import OSR.Heads.OffCutComplex
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Rubi.Stated.Common
import OSR.SymbolicDerivative.IntervalBounds

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

def rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase : CalculusRule where
  id := "integration.rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:3"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul Toolkit.powerMOfLinearEF (Toolkit.powerOfAPlusBTimesFunction .arcsin "n" (Toolkit.linearExpression "c" "d"))
  result := .app2 .mul (Toolkit.powerOfAPlusBTimesFunction .arcsin "n" (.var "c")) (.var "I1")
  integrals := [("I1", Toolkit.powerMOfLinearEF)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.eq (.var "d") (.int 0)]
  priority := 19338
  description := "RUBI 5.1.6 #3: remove a constant arcsin factor"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:3"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#3"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2)))))))) (.var "n"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2)))))))) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "n")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.pow (.var "x") (.int (2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2)))) (.pow (.var "x") (.int (4))))) (.int (2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2)))))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.pow (.var "b") (.int (2)))) (.var "n")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2)))))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))))]
  conditions := [.eq (.pow (.var "c") (.int (2))) (.int (1)), .gt (.var "n") (.int (1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  independent := ["a", "b", "c", "d", "n"]
  excluded := [(.var "x")]
  priority := 5404
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction.heads : List HeadSemantics := []

def rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:13"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2)))))))) (.var "n"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2)))))))) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "b")) (.var "n")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.pow (.var "x") (.int (2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2)))) (.pow (.var "x") (.int (4))))) (.int (2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2)))))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.pow (.var "b") (.int (2)))) (.var "n")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2)))))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))))]
  conditions := [.eq (.pow (.var "c") (.int (2))) (.int (1)), .gt (.var "n") (.int (1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  independent := ["a", "b", "c", "d", "n"]
  excluded := [(.var "x")]
  priority := 5405
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#13", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.heads : List HeadSemantics := []

/-- Integrate the release rule as printed under its source conditions. -/
def rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:36"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arcsin (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.int 2))) (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arcsin (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.int 2))) (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))))) (.int 2)) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.int 1),
    .or (.ne (.var "a") (.int 0)) (.offCutComplex (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")))]
  offCutComplex := [(.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))))]
  priority := 5428
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#36", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.1.6 #12 -/
def rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy : CalculusRule where
  id := "integration.rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:12"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.var "n"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "n")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.var "b") (.int 2))) (.var "n")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .gt (.var "n") (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 9610
  description := "RUBI 5.1.6 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:12" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#12"

/-- The heads `rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.1.6 #13 -/
def rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy : CalculusRule where
  id := "integration.rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:13"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.var "n"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "n")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.var "b") (.int 2))) (.var "n")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .gt (.var "n") (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 9611
  description := "RUBI 5.1.6 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:13" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#13"

/-- The heads `rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.1.6 #26 -/
def rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:26"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.var "n"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.int 2))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "n") (.int (-2)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 9612
  description := "RUBI 5.1.6 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:26" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#26"

/-- The heads `rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction.heads : List HeadSemantics := []

/-- RUBI 5.1.6 #27 -/
def rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:27"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.var "n"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.int 2))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "n") (.int (-2)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 9613
  description := "RUBI 5.1.6 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:27" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#27"

/-- The heads `rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction.heads : List HeadSemantics := []

/-- RUBI 5.1.6 #36 -/
def rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReductionListCopy : CalculusRule where
  id := "integration.rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:36"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arcsin (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.int 2))) (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arcsin (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.int 2))) (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))))) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.int 1),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9614
  description := "RUBI 5.1.6 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:36" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#36"

/-- RUBI 5.1.6 #37 -/
def rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:37"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arccos (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.int 2))) (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arccos (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.int 2))) (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))))) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.int 1),
    .or (.ne (.var "a") (.int 0)) (.offCutComplex (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")))]
  offCutComplex := [(.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))))]
  priority := 9615
  description := "RUBI 5.1.6 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:37" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#37"

/-- The heads `rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.1.6 #5 -/
def rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution : CalculusRule where
  id := "integration.rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "C") (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "A", "B", "C", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "B") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "c")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))) (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19020
  description := "RUBI 5.1.6 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:5" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#5"

/-- RUBI 5.1.6 #29 -/
def rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution : CalculusRule where
  id := "integration.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:29"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .arccos (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.var "n")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "p") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .tan (.var "x"))))]
  substs := [("I1", (.app1 .arccos (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))))]
  independent := ["a", "p", "n"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19021
  description := "RUBI 5.1.6 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:29" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#29"

/-- RUBI 5.1.6 #4 -/
def rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution : CalculusRule where
  id := "integration.rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19085
  description := "RUBI 5.1.6 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:4" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#4"

/-- RUBI 5.1.6 #28 -/
def rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution : CalculusRule where
  id := "integration.rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .arcsin (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.var "n")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "p") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .cot (.var "x"))))]
  substs := [("I1", (.app1 .arcsin (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))))]
  independent := ["a", "p", "n"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19086
  description := "RUBI 5.1.6 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:28" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#28"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.1.6 #3 -/
def rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution : CalculusRule where
  id := "integration.rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19338
  description := "RUBI 5.1.6 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:3" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#3"

/-- RUBI 5.1.6 #8 -/
def rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution : CalculusRule where
  id := "integration.rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:8"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "C") (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "B") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "c")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19339
  description := "RUBI 5.1.6 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:8" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#8"

/-- RUBI 5.1.6 #2 -/
def rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution : CalculusRule where
  id := "integration.rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.var "x")))) (.var "n")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19405
  description := "RUBI 5.1.6 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:2" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#2"

/-- RUBI 5.1.6 #7 -/
def rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution : CalculusRule where
  id := "integration.rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "C") (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "B") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "c")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19406
  description := "RUBI 5.1.6 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:7" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#7"

/-- RUBI 5.1.6 #33 -/
def rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution : CalculusRule where
  id := "integration.rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:33"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .arccos (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.var "n")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.int 2)) (.pow (.app2 .mul (.var "b") (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .arccos (.var "x")) (.var "n")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)))]
  independent := ["b", "n"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 19407
  description := "RUBI 5.1.6 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:33" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#33"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.1.6 #1 -/
def rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution : CalculusRule where
  id := "integration.rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.var "x")))) (.var "n")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19658
  description := "RUBI 5.1.6 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:1" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#1"

/-- RUBI 5.1.6 #6 -/
def rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution : CalculusRule where
  id := "integration.rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "C") (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "A", "B", "C", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "B") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "c")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))) (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19659
  description := "RUBI 5.1.6 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:6" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#6"

/-- RUBI 5.1.6 #32 -/
def rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution : CalculusRule where
  id := "integration.rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .arcsin (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.var "n")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.int 2)) (.pow (.app2 .mul (.var "b") (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .arcsin (.var "x")) (.var "n")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)))]
  independent := ["b", "n"]
  conditions := [.ne (.var "b") (.int 0)]
  excluded := [(.var "x")]
  priority := 19660
  description := "RUBI 5.1.6 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:32" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#32"

/-- The heads `rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 5.1.6 #30 -/
def rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting : CalculusRule where
  id := "integration.rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app1 .arcsin (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arcsin (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1))))) (.int (-1)))) (.var "m"))))]
  independent := ["u", "c", "a", "b", "n", "m"]
  conditions := [.ne (.var "u") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 206101
  description := "RUBI 5.1.6 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:30" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#30"

/-- RUBI 5.1.6 #31 -/
def rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting : CalculusRule where
  id := "integration.rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app1 .arccos (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arccos (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1))))) (.int (-1)))) (.var "m"))))]
  independent := ["u", "c", "a", "b", "n", "m"]
  conditions := [.ne (.var "u") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 206102
  description := "RUBI 5.1.6 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:31" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#31"

end

end OSR.Rubi
