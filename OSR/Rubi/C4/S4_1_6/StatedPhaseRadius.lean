module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.6: a sum of a cosine and a sine as one cosine -/

namespace OSR.Rubi.S4_1_6

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.6 #4, where the square root of b^2 + c^2 is not 0 -/
def rule4_nonzero_radius : CRule where
  id := "integration.rubi_4_1_6_r4_nonzero_radius"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2)) (.app1 .cos (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Atan2"⟩ (.args [(.var "b"), (.var "c")]))))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "c"]
  conditions := [.ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2)) (.int 0)]
  priority := 204320
  description := "RUBI 4.1.6 #4, where the square root of b^2 + c^2 is not 0"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:4" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#4"

/-- The heads `rule4_nonzero_radius` uses, with their registered meanings. -/
noncomputable def rule4_nonzero_radius.heads : List OSR.HeadSem := [OSR.Heads.atan2]

end OSR.Rubi.S4_1_6
