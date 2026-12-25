module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.3.2.1: logarithms with an absolute value for ℝ, and off the branch cut for ℂ -/

namespace OSR.Rubi.S4_3_2_1

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.2.1 #9, for both signs of the argument of the logarithm -/
def rule9_both_signs : CRule where
  id := "integration.rubi_4_3_2_1_r9_both_signs"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "e"), (.var "f"), (.var "b")])) (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))))
  independent := ["c", "d", "e", "f", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d"))) (.int 0),
    .ne (.fn "k" (.args [(.var "a"), (.var "e"), (.var "f"), (.var "b")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204745
  description := "RUBI 4.3.2.1 #9, for both signs of the argument of the logarithm"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:9" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#9"

/-- The heads `rule9_both_signs` uses, with their registered meanings. -/
noncomputable def rule9_both_signs.heads : List OSR.HeadSem := []

/-- RUBI 4.3.2.1 #9, off the branch cut of the logarithm -/
def rule9_offCut : CRule where
  id := "integration.rubi_4_3_2_1_r9_off_cut"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "e"), (.var "f"), (.var "b")])) (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))))
  independent := ["c", "d", "e", "f", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d"))) (.int 0),
    .ne (.fn "k" (.args [(.var "a"), (.var "e"), (.var "f"), (.var "b")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "e"), (.var "f"), (.var "b")])) (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))]
  priority := 204745
  description := "RUBI 4.3.2.1 #9, off the branch cut of the logarithm"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:9" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#9"

/-- The heads `rule9_offCut` uses, with their registered meanings. -/
noncomputable def rule9_offCut.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_3_2_1
