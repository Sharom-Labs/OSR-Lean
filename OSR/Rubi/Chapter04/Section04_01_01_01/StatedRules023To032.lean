module

public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules008To032
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.1.1: variants of the elliptic rules (core v2 layout, docs/core-v2.md)

The conditions added here keep the elliptic parameter at most `1` (below `1` for `EllipticF` and
`EllipticPi`), so that the results are real at every amplitude. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.1.1 #20 with the condition a - b > 0, under which the result is real at every amplitude -/
def rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:20"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2))) (.pow (.var "d") (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 0)]
  priority := 203856
  description := "RUBI 4.1.1.1 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:20" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#20"

/-- The heads `rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate.heads : List HeadSemantics := rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm.heads

/-- RUBI 4.1.1.1 #21 with the condition a + b > 0, under which the result is real at every amplitude -/
def rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:21"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 2))) (.pow (.var "d") (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.app2 .add (.var "a") (.var "b")) (.int 0)]
  priority := 203857
  description := "RUBI 4.1.1.1 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:21" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#21"

/-- The heads `rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate.heads : List HeadSemantics := rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.heads

/-- RUBI 4.1.1.1 #24 with the condition a - b > 0, under which the result is real at every amplitude -/
def rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 0)]
  priority := 203864
  description := "RUBI 4.1.1.1 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:24" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#24"

/-- The heads `rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate.heads : List HeadSemantics := rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm.heads

/-- RUBI 4.1.1.1 #25 with the condition a + b > 0, under which the result is real at every amplitude -/
def rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.app2 .add (.var "a") (.var "b")) (.int 0)]
  priority := 203865
  description := "RUBI 4.1.1.1 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:25" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#25"

/-- The heads `rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate.heads : List HeadSemantics := rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.heads

end

end OSR.Rubi
