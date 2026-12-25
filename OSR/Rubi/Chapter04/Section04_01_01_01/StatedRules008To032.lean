module

public import OSR.Heads.EllipticE
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.1.1 (a+b sin)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.1.1 #7 -/
def rubi04_01_01_01Rule008SqrtSinClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule008SqrtSinClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:7"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.int 2)])))
  independent := ["c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 203843
  description := "RUBI 4.1.1.1 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:7" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#7"

/-- The heads `rubi04_01_01_01Rule008SqrtSinClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule008SqrtSinClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 4.1.1.1 #8 -/
def rubi04_01_01_01Rule009OneOverSqrtSinClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule009OneOverSqrtSinClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.int 2)])))
  independent := ["c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 203844
  description := "RUBI 4.1.1.1 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:8" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#8"

/-- The heads `rubi04_01_01_01Rule009OneOverSqrtSinClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule009OneOverSqrtSinClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 4.1.1.1 #20 -/
def rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:20"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2))) (.pow (.var "d") (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203856
  description := "RUBI 4.1.1.1 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:20" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#20"

/-- The heads `rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 4.1.1.1 #21 -/
def rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:21"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 2))) (.pow (.var "d") (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203857
  description := "RUBI 4.1.1.1 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:21" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#21"

/-- The heads `rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 4.1.1.1 #24 -/
def rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203864
  description := "RUBI 4.1.1.1 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:24" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#24"

/-- The heads `rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 4.1.1.1 #25 -/
def rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm : CalculusRule where
  id := "integration.rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203865
  description := "RUBI 4.1.1.1 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:25" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#25"

/-- The heads `rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

end

end OSR.Rubi
