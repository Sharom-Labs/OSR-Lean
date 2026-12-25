module

public import OSR.Heads.FresnelC
public import OSR.Heads.FresnelS
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.12 (e x)^m (a+b sin(c+d x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.12 #1 -/
def rubi04_01_12Rule001SinOfLinearSquaredClosedForm : CalculusRule where
  id := "integration.rubi04_01_12Rule001SinOfLinearSquaredClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:1"
  shape := .antideriv; x := "x"
  body := (.app1 .sin (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.var "f") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.pow (.const .pi) (.int (-1)))) (.int 2)) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])))
  independent := ["d", "e", "f"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204559
  description := "RUBI 4.1.12 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:1" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#1"

/-- The heads `rubi04_01_12Rule001SinOfLinearSquaredClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule001SinOfLinearSquaredClosedForm.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 4.1.12 #1 where the square root of `d` has a value and is not 0. -/
def rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:1"
  shape := .antideriv; x := "x"
  body := (.app1 .sin (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.var "f") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.pow (.const .pi) (.int (-1)))) (.int 2)) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])))
  independent := ["d", "e", "f"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .root (.var "d") (.int 2)) (.int 0)]
  priority := 204559
  description := "RUBI 4.1.12 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:1" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#1"

/-- The heads `rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate.heads : List HeadSemantics := rubi04_01_12Rule001SinOfLinearSquaredClosedForm.heads

/-- RUBI 4.1.12 #2 -/
def rubi04_01_12Rule002CosOfLinearSquaredClosedForm : CalculusRule where
  id := "integration.rubi04_01_12Rule002CosOfLinearSquaredClosedForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:2"
  shape := .antideriv; x := "x"
  body := (.app1 .cos (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.var "f") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.pow (.const .pi) (.int (-1)))) (.int 2)) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])))
  independent := ["d", "e", "f"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204560
  description := "RUBI 4.1.12 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:2" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#2"

/-- The heads `rubi04_01_12Rule002CosOfLinearSquaredClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule002CosOfLinearSquaredClosedForm.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 4.1.12 #2 where the square root of `d` has a value and is not 0. -/
def rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:2"
  shape := .antideriv; x := "x"
  body := (.app1 .cos (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.var "f") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.pow (.const .pi) (.int (-1)))) (.int 2)) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])))
  independent := ["d", "e", "f"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .root (.var "d") (.int 2)) (.int 0)]
  priority := 204560
  description := "RUBI 4.1.12 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:2" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#2"

/-- The heads `rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate.heads : List HeadSemantics := rubi04_01_12Rule002CosOfLinearSquaredClosedForm.heads

end

end OSR.Rubi
