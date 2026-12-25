module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.6: logarithms of a + b cos(d + e x) + c sin(d + e x), off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.6 #15, off the branch cut of the logarithm -/
def rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "C"))) (.var "x")) (.pow (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C")))) (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "c")) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "C")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "A")) (.pow (.var "b") (.int 2)))) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))))) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "d"), (.var "e"), (.var "c")])) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.var "b")) (.var "c")) (.var "e")) (.int (-1)))))
  independent := ["A", "B", "d", "e", "C", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.fn "k" (.args [(.var "a"), (.var "b"), (.var "d"), (.var "e"), (.var "c")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "d"), (.var "e"), (.var "c")])) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))))]
  priority := 204335
  description := "RUBI 4.1.6 #15, off the branch cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:15" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#15"

/-- The heads `rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.6 #16, off the branch cut of the logarithm -/
def rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "C"))) (.var "x")) (.pow (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "C")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "A"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.var "C"))) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "d"), (.var "e"), (.var "c")])) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.var "b")) (.var "e")) (.int (-1)))))
  independent := ["A", "C", "d", "e", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.fn "k" (.args [(.var "a"), (.var "b"), (.var "d"), (.var "e"), (.var "c")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "d"), (.var "e"), (.var "c")])) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))))]
  priority := 204336
  description := "RUBI 4.1.6 #16, off the branch cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:16" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#16"

/-- The heads `rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.6 #17, off the branch cut of the logarithm -/
def rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.var "x")) (.pow (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "B")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "A"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.var "B"))) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "d"), (.var "e"), (.var "c")])) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.var "c")) (.var "e")) (.int (-1)))))
  independent := ["A", "B", "d", "e", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.fn "k" (.args [(.var "a"), (.var "b"), (.var "d"), (.var "e"), (.var "c")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "d"), (.var "e"), (.var "c")])) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))))]
  priority := 204337
  description := "RUBI 4.1.6 #17, off the branch cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:17" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#17"

/-- The heads `rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
