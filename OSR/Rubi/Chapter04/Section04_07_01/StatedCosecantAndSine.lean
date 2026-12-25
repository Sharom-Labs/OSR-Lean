module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 4.7.1: the corrected form of the rule for `(c csc)^m (d sin)^n`

RUBI's rule #6 has a secant and a cosine in the integrand, but a cosecant and a sine in its result.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.1 #6 with a cosecant and a sine in the integrand -/
def rubi04_07_01Rule006FunctionTimesSecPowerTimesCosPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi04_07_01Rule006FunctionTimesSecPowerTimesCosPowerRewritingCorrected"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205441
  description := "RUBI 4.7.1 #6, corrected"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:6" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#6"

/-- The heads `rubi04_07_01Rule006FunctionTimesSecPowerTimesCosPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule006FunctionTimesSecPowerTimesCosPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #6 with a cosecant and a sine in the integrand, over ℝ -/
def rubi04_07_01Rule006FunctionTimesSecPowerTimesCosPowerRewritingNondegenerateCorrected : CalculusRule where
  id := "integration.rubi04_07_01Rule006FunctionTimesSecPowerTimesCosPowerRewritingNondegenerateCorrected"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.or (.int (.var "m")) (.gt (.app2 .mul (.var "c") (.var "d")) (.int 0))]
  priority := 205441
  description := "RUBI 4.7.1 #6, corrected"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:6" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#6"

/-- The heads `rubi04_07_01Rule006FunctionTimesSecPowerTimesCosPowerRewritingNondegenerateCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule006FunctionTimesSecPowerTimesCosPowerRewritingNondegenerateCorrected.heads : List HeadSemantics := []

end OSR.Rubi
