module

public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.5.10 (c+d x)^m (a+b sec)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.5.10 #1 -/
def rubi04_05_10Rule001LinearPowerTimesCscReduction : CalculusRule where
  id := "integration.rubi04_05_10Rule001LinearPowerTimesCscReduction"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .csc (.app2 .add (.app2 .add (.var "e") (.app2 .mul (.var "k") (.const .pi))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.int 0) (.app2 .mul (.var "fz") (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "x")))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .arctanh (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "k")) (.const .pi))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.head ⟨"nums1", "i"⟩ (.args []))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.head ⟨"nums1", "i"⟩ (.args []))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.head ⟨"nums1", "i"⟩ (.args []))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "k")) (.const .pi)))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x"))))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "k")) (.const .pi))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x")))))))))]
  independent := ["c", "d", "m", "e", "k", "f", "fz"]
  conditions := [.int (.app2 .mul (.int 2) (.var "k")),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "k") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 205402
  description := "RUBI 4.5.10 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:1" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#1"

/-- The heads `rubi04_05_10Rule001LinearPowerTimesCscReduction` uses, with their registered meanings. -/
noncomputable def rubi04_05_10Rule001LinearPowerTimesCscReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.5.10 #2 -/
def rubi04_05_10Rule002LinearPowerTimesCscReduction : CalculusRule where
  id := "integration.rubi04_05_10Rule002LinearPowerTimesCscReduction"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .csc (.app2 .add (.app2 .add (.var "e") (.app2 .mul (.var "k") (.const .pi))) (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .arctanh (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "k")) (.const .pi))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))) (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.var "f") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.var "f") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "k")) (.const .pi)))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "k")) (.const .pi))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))))]
  independent := ["c", "d", "m", "e", "k", "f"]
  conditions := [.int (.app2 .mul (.int 2) (.var "k")),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "k") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 205403
  description := "RUBI 4.5.10 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:2" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#2"

/-- The heads `rubi04_05_10Rule002LinearPowerTimesCscReduction` uses, with their registered meanings. -/
noncomputable def rubi04_05_10Rule002LinearPowerTimesCscReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.5.10 #3 -/
def rubi04_05_10Rule003LinearPowerTimesCscReduction : CalculusRule where
  id := "integration.rubi04_05_10Rule003LinearPowerTimesCscReduction"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.int 0) (.app2 .mul (.var "fz") (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "x")))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .arctanh (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.head ⟨"nums1", "i"⟩ (.args []))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.head ⟨"nums1", "i"⟩ (.args []))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.head ⟨"nums1", "i"⟩ (.args []))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x"))))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .add (.int 1) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x"))))))))]
  independent := ["c", "d", "m", "e", "f", "fz"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 205404
  description := "RUBI 4.5.10 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:3" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#3"

/-- The heads `rubi04_05_10Rule003LinearPowerTimesCscReduction` uses, with their registered meanings. -/
noncomputable def rubi04_05_10Rule003LinearPowerTimesCscReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.5.10 #4 -/
def rubi04_05_10Rule004LinearPowerTimesCscReduction : CalculusRule where
  id := "integration.rubi04_05_10Rule004LinearPowerTimesCscReduction"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .arctanh (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.var "f") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.var "f") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))))]
  independent := ["c", "d", "m", "e", "f"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 205405
  description := "RUBI 4.5.10 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:4" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#4"

/-- The heads `rubi04_05_10Rule004LinearPowerTimesCscReduction` uses, with their registered meanings. -/
noncomputable def rubi04_05_10Rule004LinearPowerTimesCscReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

end

end OSR.Rubi
