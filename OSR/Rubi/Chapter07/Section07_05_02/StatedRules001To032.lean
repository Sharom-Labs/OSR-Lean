module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.5.2 #1 -/
def rubi07_05_02Rule001ArcsechOfLinearReduction : CalculusRule where
  id := "integration.rubi07_05_02Rule001ArcsechOfLinearReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:1"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arccosh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .arccosh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.pow (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.int 2)) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int (-1)))))]
  independent := ["c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 207741
  description := "RUBI 7.5.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:1" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#1"

/-- The heads `rubi07_05_02Rule001ArcsechOfLinearReduction` uses. -/
noncomputable def rubi07_05_02Rule001ArcsechOfLinearReduction.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #2 -/
def rubi07_05_02Rule002ArccschOfLinearReduction : CalculusRule where
  id := "integration.rubi07_05_02Rule002ArccschOfLinearReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:2"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arcsinh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .arcsinh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207742
  description := "RUBI 7.5.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:2" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#2"

/-- RUBI 7.5.2 #3 -/
def rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitution : CalculusRule where
  id := "integration.rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:3"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.var "x") (.int (-1)))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207743
  description := "RUBI 7.5.2 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:3" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#3"

/-- RUBI 7.5.2 #4 -/
def rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitution : CalculusRule where
  id := "integration.rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:4"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.var "x") (.int (-1)))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207744
  description := "RUBI 7.5.2 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:4" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#4"

/-- RUBI 7.5.2 #5 -/
def rubi07_05_02Rule005PowerOfLinearInArcsechOfLinearUnevaluated : CalculusRule where
  id := "integration.rubi07_05_02Rule005PowerOfLinearInArcsechOfLinearUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := []
  priority := 207745
  description := "RUBI 7.5.2 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:5" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#5"

/-- RUBI 7.5.2 #6 -/
def rubi07_05_02Rule006PowerOfLinearInArccschOfLinearUnevaluated : CalculusRule where
  id := "integration.rubi07_05_02Rule006PowerOfLinearInArccschOfLinearUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := []
  priority := 207746
  description := "RUBI 7.5.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:6" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#6"

/-- RUBI 7.5.2 #7 -/
def rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution : CalculusRule where
  id := "integration.rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207747
  description := "RUBI 7.5.2 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:7" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#7"

/-- RUBI 7.5.2 #8 -/
def rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution : CalculusRule where
  id := "integration.rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:8"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207748
  description := "RUBI 7.5.2 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:8" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#8"

/-- RUBI 7.5.2 #9 -/
def rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution : CalculusRule where
  id := "integration.rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .sech (.var "x"))) (.app1 .tanh (.var "x"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .mul (.var "f") (.app1 .sech (.var "x")))) (.var "m"))))]
  substs := [("I1", (.app1 .arccosh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .or (.int (.var "m")) (.gt (.var "d") (.int 0))]
  priority := 207749
  description := "RUBI 7.5.2 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:9" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#9"

/-- The heads `rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution` uses. -/
noncomputable def rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #10 -/
def rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution : CalculusRule where
  id := "integration.rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .csch (.var "x"))) (.app1 .coth (.var "x"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .mul (.var "f") (.app1 .csch (.var "x")))) (.var "m"))))]
  substs := [("I1", (.app1 .arcsinh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .or (.int (.var "m")) (.gt (.var "d") (.int 0))]
  priority := 207750
  description := "RUBI 7.5.2 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:10" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#10"

/-- The heads `rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution` uses. -/
noncomputable def rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #11 -/
def rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution : CalculusRule where
  id := "integration.rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:11"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207751
  description := "RUBI 7.5.2 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:11" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#11"

/-- RUBI 7.5.2 #12 -/
def rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution : CalculusRule where
  id := "integration.rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:12"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207752
  description := "RUBI 7.5.2 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:12" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#12"

/-- RUBI 7.5.2 #13 -/
def rubi07_05_02Rule015LinearPowerTimesPowerOfLinearInArcsechOfLinearUnevaluated : CalculusRule where
  id := "integration.rubi07_05_02Rule015LinearPowerTimesPowerOfLinearInArcsechOfLinearUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "p"]
  conditions := []
  priority := 207753
  description := "RUBI 7.5.2 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:13" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#13"

/-- RUBI 7.5.2 #14 -/
def rubi07_05_02Rule016LinearPowerTimesPowerOfLinearInArccschOfLinearUnevaluated : CalculusRule where
  id := "integration.rubi07_05_02Rule016LinearPowerTimesPowerOfLinearInArccschOfLinearUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "p"]
  conditions := []
  priority := 207754
  description := "RUBI 7.5.2 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:14" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#14"

/-- RUBI 7.5.2 #15 -/
def rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting : CalculusRule where
  id := "integration.rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.int (-1)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arccosh (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1)))))) (.var "m"))))]
  independent := ["u", "c", "a", "b", "n", "m"]
  priority := 207755
  description := "RUBI 7.5.2 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:15" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#15"

/-- The heads `rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting` uses. -/
noncomputable def rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #16 -/
def rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting : CalculusRule where
  id := "integration.rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.int (-1)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arcsinh (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1)))))) (.var "m"))))]
  independent := ["u", "c", "a", "b", "n", "m"]
  priority := 207756
  description := "RUBI 7.5.2 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:16" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#16"

/-- The heads `rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting` uses. -/
noncomputable def rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #17 -/
def rubi07_05_02Rule019ExpOfArcsechReduction : CalculusRule where
  id := "integration.rubi07_05_02Rule019ExpOfArcsechReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:17"
  shape := .antiderivRec; x := "x"
  body := (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))) (.app2 .mul (.app1 .ln (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x")))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.int (-1)))) (.int 2))))]
  independent := ["a"]
  conditions := []
  offCutComplex := [(.var "x")]
  priority := 207757
  description := "RUBI 7.5.2 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:17" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#17"

/-- The heads `rubi07_05_02Rule019ExpOfArcsechReduction` uses. -/
noncomputable def rubi07_05_02Rule019ExpOfArcsechReduction.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #18 -/
def rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction : CalculusRule where
  id := "integration.rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:18"
  shape := .antiderivRec; x := "x"
  body := (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.int (-1)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.int (-1)))))) (.app2 .mul (.app2 .mul (.var "p") (.pow (.var "a") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "p") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.int 2))) (.pow (.var "a") (.int (-1)))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.int (-1)))) (.int 2))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.var "x") (.var "p")) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "x") (.var "p")))) (.int 2))) (.int (-1)))))]
  independent := ["a", "p"]
  conditions := [.ne (.var "p") (.int 0)]
  priority := 207758
  description := "RUBI 7.5.2 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:18" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#18"

/-- The heads `rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction` uses. -/
noncomputable def rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #19 -/
def rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion : CalculusRule where
  id := "integration.rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:19"
  shape := .antiderivRec; x := "x"
  body := (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.var "x") (.var "p")) (.int (-1))))),
    ("I2", (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "p")))) (.int (-1))))) (.int 2)))]
  independent := ["a", "p"]
  priority := 207759
  description := "RUBI 7.5.2 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:19" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#19"

/-- The heads `rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion` uses. -/
noncomputable def rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #20 -/
def rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting : CalculusRule where
  id := "integration.rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:20"
  shape := .antiderivRec; x := "x"
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arccosh (.pow (.var "u") (.int (-1))))))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.var "u") (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "u"))) (.pow (.app2 .add (.int 1) (.var "u")) (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u") (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "u"))) (.pow (.app2 .add (.int 1) (.var "u")) (.int (-1)))) (.int 2)))) (.var "n")))]
  independent := ["n", "u"]
  conditions := [.int (.var "n")]
  priority := 207760
  description := "RUBI 7.5.2 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:20" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#20"

/-- The heads `rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting` uses. -/
noncomputable def rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #21 -/
def rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting : CalculusRule where
  id := "integration.rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:21"
  shape := .antiderivRec; x := "x"
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arcsinh (.pow (.var "u") (.int (-1))))))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.int 1) (.pow (.var "u") (.int (-1)))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.pow (.var "u") (.int 2)) (.int (-1))))) (.int 2))) (.var "n")))]
  independent := ["n", "u"]
  conditions := [.int (.var "n")]
  priority := 207761
  description := "RUBI 7.5.2 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:21" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#21"

/-- The heads `rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting` uses. -/
noncomputable def rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #22 -/
def rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction : CalculusRule where
  id := "integration.rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.int (-1))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "p")) (.pow (.var "x") (.var "p"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.int 2)) (.pow (.var "a") (.int (-1)))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.int (-1)))) (.int 2))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "x") (.var "p")))) (.int 2))) (.pow (.pow (.var "x") (.app2 .add (.var "p") (.int 1))) (.int (-1)))))]
  independent := ["a", "p"]
  conditions := [.ne (.var "p") (.int 0)]
  priority := 207762
  description := "RUBI 7.5.2 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:22" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#22"

/-- The heads `rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction` uses. -/
noncomputable def rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #23 -/
def rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction : CalculusRule where
  id := "integration.rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.int (-1))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.int (-1)))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "p") (.pow (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "p") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.int 2))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.int (-1)))) (.int 2))) (.var "I2")))
  integrals := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "p"))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "p")))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "x") (.var "p")))) (.int 2))) (.int (-1)))))]
  independent := ["m", "a", "p"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 207763
  description := "RUBI 7.5.2 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:23" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#23"

/-- The heads `rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction` uses. -/
noncomputable def rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #24 -/
def rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion : CalculusRule where
  id := "integration.rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "p"))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "p")))) (.int (-1))))) (.int 2))))]
  independent := ["m", "a", "p"]
  priority := 207764
  description := "RUBI 7.5.2 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:24" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#24"

/-- The heads `rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion` uses. -/
noncomputable def rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #25 -/
def rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting : CalculusRule where
  id := "integration.rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arccosh (.pow (.var "u") (.int (-1)))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.var "u") (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "u"))) (.pow (.app2 .add (.int 1) (.var "u")) (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u") (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "u"))) (.pow (.app2 .add (.int 1) (.var "u")) (.int (-1)))) (.int 2)))) (.var "n"))))]
  independent := ["m", "n", "u"]
  conditions := [.int (.var "n")]
  priority := 207765
  description := "RUBI 7.5.2 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:25" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#25"

/-- The heads `rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting` uses. -/
noncomputable def rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #26 -/
def rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting : CalculusRule where
  id := "integration.rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arcsinh (.pow (.var "u") (.int (-1)))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.int 1) (.pow (.var "u") (.int (-1)))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.pow (.var "u") (.int 2)) (.int (-1))))) (.int 2))) (.var "n"))))]
  independent := ["m", "n", "u"]
  conditions := [.int (.var "n")]
  priority := 207766
  description := "RUBI 7.5.2 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:26" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#26"

/-- The heads `rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting` uses. -/
noncomputable def rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #27 -/
def rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "a") (.var "c")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.eq (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "c") (.int 2)))) (.int 0)]
  priority := 207767
  description := "RUBI 7.5.2 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:27" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#27"

/-- The heads `rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion` uses. -/
noncomputable def rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #28 -/
def rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "a") (.pow (.var "c") (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.eq (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "c") (.int 2)))) (.int 0)]
  priority := 207768
  description := "RUBI 7.5.2 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:28" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#28"

/-- The heads `rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion` uses. -/
noncomputable def rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #29 -/
def rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "a") (.var "c")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "m", "c", "a", "b"]
  conditions := [.eq (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "c") (.int 2)))) (.int 0)]
  priority := 207769
  description := "RUBI 7.5.2 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:29" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#29"

/-- The heads `rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion` uses. -/
noncomputable def rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #30 -/
def rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.app2 .mul (.var "a") (.pow (.var "c") (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "m", "c", "a", "b"]
  conditions := [.eq (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "c") (.int 2)))) (.int 0)]
  priority := 207770
  description := "RUBI 7.5.2 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:30" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#30"

/-- The heads `rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion` uses. -/
noncomputable def rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion.heads : List HeadSemantics := []

end

end OSR.Rubi
