module

public import OSR.Heads.Hypergeometric2F1
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.7.7 F^(c (a+b x)) hyper(d+e x)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.7.7 #19 -/
def rubi06_07_07Rule021ExpTimesSechPowerClosedForm : CalculusRule where
  id := "integration.rubi06_07_07Rule021ExpTimesSechPowerClosedForm"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sech (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "n")) (.app1 .exp (.app2 .mul (.var "n") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "n")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.var "n"), (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.int 2) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))])))
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "e") (.int 0),
    .or (.nint (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))) (.gt (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.int 2) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]
  priority := 206815
  description := "RUBI 6.7.7 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:19" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#19"

/-- The heads `rubi06_07_07Rule021ExpTimesSechPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi06_07_07Rule021ExpTimesSechPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- RUBI 6.7.7 #19 for `n/2 + b c Log[F]/(2 e)` that is not `0, -1, -2, …`. -/
def rubi06_07_07Rule021ExpTimesSechPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi06_07_07Rule021ExpTimesSechPowerClosedFormNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sech (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "n")) (.app1 .exp (.app2 .mul (.var "n") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "n")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.var "n"), (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.int 2) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))])))
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1),
    .or (.nint (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))) (.gt (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.int 0))]
  priority := 206815
  description := "RUBI 6.7.7 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:19" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#19"

/-- The heads `rubi06_07_07Rule021ExpTimesSechPowerClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi06_07_07Rule021ExpTimesSechPowerClosedFormNondegenerate.heads : List HeadSemantics := rubi06_07_07Rule021ExpTimesSechPowerClosedForm.heads

/-- RUBI 6.7.7 #20 -/
def rubi06_07_07Rule022ExpTimesCschPowerClosedForm : CalculusRule where
  id := "integration.rubi06_07_07Rule022ExpTimesCschPowerClosedForm"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .csch (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int (-2)) (.var "n")) (.app1 .exp (.app2 .mul (.var "n") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "n")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.var "n"), (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app1 .exp (.app2 .mul (.int 2) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))])))
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 206816
  description := "RUBI 6.7.7 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:20" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#20"

/-- The heads `rubi06_07_07Rule022ExpTimesCschPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi06_07_07Rule022ExpTimesCschPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- RUBI 6.7.7 #20 for `n < 0` and `n/2 + b c Log[F]/(2 e)` that is not `0, -1, -2, …`. -/
def rubi06_07_07Rule022ExpTimesCschPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi06_07_07Rule022ExpTimesCschPowerClosedFormNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .csch (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int (-2)) (.var "n")) (.app1 .exp (.app2 .mul (.var "n") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "n")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.var "n"), (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app1 .exp (.app2 .mul (.int 2) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))])))
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.int 0) (.var "n"),
    .or (.nint (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))) (.gt (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.int 0))]
  priority := 206816
  description := "RUBI 6.7.7 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:20" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#20"

/-- The heads `rubi06_07_07Rule022ExpTimesCschPowerClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi06_07_07Rule022ExpTimesCschPowerClosedFormNondegenerate.heads : List HeadSemantics := rubi06_07_07Rule022ExpTimesCschPowerClosedForm.heads

end

end OSR.Rubi
