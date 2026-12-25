module

public import OSR.Heads.ExpIntegralEi
public import OSR.Heads.IncompleteGamma
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 2.1 #3 -/
def rubi02_01Rule004ExpOverLinearClosedForm : CalculusRule where
  id := "integration.rubi02_01Rule004ExpOverLinearClosedForm"; legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.pow (.var "d") (.int (-1))))))) (.pow (.var "d") (.int (-1)))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app1 .ln (.var "F"))) (.pow (.var "d") (.int (-1))))])))
  independent := ["F", "g", "e", "f", "c", "d"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "F") (.int 1)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app1 .ln (.var "F"))) (.pow (.var "d") (.int (-1))))]
  priority := 203293
  description := "RUBI 2.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:3" "2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m#3"

/-- The heads `rubi02_01Rule004ExpOverLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi02_01Rule004ExpOverLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.expIntegralEi]

/-- RUBI 2.1 #4 -/
def rubi02_01Rule005LinearPowerTimesExpClosedForm : CalculusRule where
  id := "integration.rubi02_01Rule005LinearPowerTimesExpClosedForm"; legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.pow (.var "d") (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.app2 .add (.var "m") (.int 1))) (.pow (.var "g") (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .ln (.var "F")) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "g")) (.app1 .ln (.var "F"))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))])))
  independent := ["c", "d", "m", "F", "g", "e", "f"]
  conditions := [.int (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203294
  description := "RUBI 2.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:4" "2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m#4"

/-- The heads `rubi02_01Rule005LinearPowerTimesExpClosedForm` uses, with their registered meanings. -/
noncomputable def rubi02_01Rule005LinearPowerTimesExpClosedForm.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

/-- RUBI 2.1 #4 for `m > 0`. -/
def rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate"; legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.pow (.var "d") (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.app2 .add (.var "m") (.int 1))) (.pow (.var "g") (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .ln (.var "F")) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "g")) (.app1 .ln (.var "F"))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))])))
  independent := ["c", "d", "m", "F", "g", "e", "f"]
  conditions := [.int (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.var "m") (.int 0)]
  priority := 203294
  description := "RUBI 2.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:4" "2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m#4"

/-- The heads `rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate.heads : List HeadSemantics := rubi02_01Rule005LinearPowerTimesExpClosedForm.heads

/-- RUBI 2.1 #6 -/
def rubi02_01Rule007LinearPowerTimesExpClosedForm : CalculusRule where
  id := "integration.rubi02_01Rule007LinearPowerTimesExpClosedForm"; legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.pow (.var "d") (.int (-1)))))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "g")) (.app1 .ln (.var "F"))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.fn "k" (.args [(.var "m")])) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "g")) (.app1 .ln (.var "F"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.int (-1)))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "g")) (.app1 .ln (.var "F"))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))])))
  independent := ["c", "d", "m", "F", "g", "e", "f"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "F") (.int 1)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "g")) (.app1 .ln (.var "F"))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  priority := 203296
  description := "RUBI 2.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:6" "2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m#6"

/-- The heads `rubi02_01Rule007LinearPowerTimesExpClosedForm` uses, with their registered meanings. -/
noncomputable def rubi02_01Rule007LinearPowerTimesExpClosedForm.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

/-- RUBI 2.1 #6 for `f g ln(F)/d < 0`. -/
def rubi02_01Rule007LinearPowerTimesExpClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi02_01Rule007LinearPowerTimesExpClosedFormNondegenerate"; legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.pow (.var "d") (.int (-1)))))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "g")) (.app1 .ln (.var "F"))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.fn "k" (.args [(.var "m")])) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "g")) (.app1 .ln (.var "F"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.int (-1)))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "g")) (.app1 .ln (.var "F"))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))])))
  independent := ["c", "d", "m", "F", "g", "e", "f"]
  conditions := [.nint (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "F") (.int 1),
    .int (.fn "k" (.args [(.var "m")])),
    .gt (.int 0) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app1 .ln (.var "F"))) (.pow (.var "d") (.int (-1))))]
  priority := 203296
  description := "RUBI 2.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:6" "2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m#6"

/-- The heads `rubi02_01Rule007LinearPowerTimesExpClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi02_01Rule007LinearPowerTimesExpClosedFormNondegenerate.heads : List HeadSemantics := rubi02_01Rule007LinearPowerTimesExpClosedForm.heads

end

end OSR.Rubi
