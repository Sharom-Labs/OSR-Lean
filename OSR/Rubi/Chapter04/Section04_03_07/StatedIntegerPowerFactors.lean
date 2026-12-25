module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section

/-! # Rubi section 4.3.7: a power of an integer power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.7 #15, off the branch cut of the new base -/
def rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "n"))) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["b", "e", "f", "n", "p"]
  conditions := [.int (.var "n"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  offCutComplex := [(.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1))))]
  priority := 204874
  description := "RUBI 4.3.7 #15, off the branch cut of the new base"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:15" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#15"

/-- The heads `rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.3.7 #15, with absolute values -/
def rubi04_03_07Rule002FunctionTimesTanPowerRewritingRealForm : CalculusRule where
  id := "integration.rubi04_03_07Rule002FunctionTimesTanPowerRewritingRealForm"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1))))) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1))))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["b", "e", "f", "n", "p"]
  conditions := [.int (.var "n"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 204874
  description := "RUBI 4.3.7 #15, with absolute values"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:15" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#15"

/-- The heads `rubi04_03_07Rule002FunctionTimesTanPowerRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule002FunctionTimesTanPowerRewritingRealForm.heads : List HeadSemantics := []

end OSR.Rubi
