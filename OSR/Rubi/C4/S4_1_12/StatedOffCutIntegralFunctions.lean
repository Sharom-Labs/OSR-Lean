module

public import OSR.HeadSemantics
public import OSR.Heads.CosIntegral
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.12: CosIntegral, off the branch cut -/

namespace OSR.Rubi.S4_1_12

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.12 #24, off the branch cut of the special function -/
def rule26_offCut : CRule where
  id := "integration.rubi_4_1_12_r24_off_cut"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))])) (.pow (.var "n") (.int (-1))))
  independent := ["d", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))]
  priority := 204584
  description := "RUBI 4.1.12 #24, off the branch cut of the special function"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:24" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#24"

/-- The heads `rule26_offCut` uses, with their registered meanings. -/
noncomputable def rule26_offCut.heads : List OSR.HeadSem := [OSR.Heads.cosIntegral]

end OSR.Rubi.S4_1_12
