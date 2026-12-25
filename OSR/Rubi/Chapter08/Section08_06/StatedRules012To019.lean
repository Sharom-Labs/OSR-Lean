module

public import OSR.Heads.Gamma
public import OSR.Heads.LogGamma
public import OSR.Heads.PolyGamma
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.6 Gamma functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.6 #10 -/
def rubi08_06Rule012LogGammaClosedForm : CalculusRule where
  id := "integration.rubi08_06Rule012LogGammaClosedForm"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:10"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "LogGamma"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.int (-2)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.var "b") (.int (-1))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207997
  description := "RUBI 8.6 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:10" "8 Special functions/8.6 Gamma functions.m#10"

/-- The heads `rubi08_06Rule012LogGammaClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule012LogGammaClosedForm.heads : List HeadSemantics := [OSR.Heads.logGamma, OSR.Heads.polyGamma]

/-- RUBI 8.6 #11 -/
def rubi08_06Rule013LinearPowerTimesLogGammaReduction : CalculusRule where
  id := "integration.rubi08_06Rule013LinearPowerTimesLogGammaReduction"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "LogGamma"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.int (-2)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.int (-2)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207998
  description := "RUBI 8.6 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:11" "8 Special functions/8.6 Gamma functions.m#11"

/-- The heads `rubi08_06Rule013LinearPowerTimesLogGammaReduction` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads : List HeadSemantics := [OSR.Heads.logGamma, OSR.Heads.polyGamma]

/-- RUBI 8.6 #12 -/
def rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated : CalculusRule where
  id := "integration.rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "LogGamma"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "LogGamma"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207999
  description := "RUBI 8.6 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:12" "8 Special functions/8.6 Gamma functions.m#12"

/-- The heads `rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated.heads : List HeadSemantics := [OSR.Heads.logGamma]

/-- RUBI 8.6 #13 -/
def rubi08_06Rule015PolygammaClosedForm : CalculusRule where
  id := "integration.rubi08_06Rule015PolygammaClosedForm"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:13"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.var "b") (.int (-1))))
  independent := ["n", "a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 208000
  description := "RUBI 8.6 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:13" "8 Special functions/8.6 Gamma functions.m#13"

/-- The heads `rubi08_06Rule015PolygammaClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule015PolygammaClosedForm.heads : List HeadSemantics := [OSR.Heads.polyGamma]

/-- RUBI 8.6 #13 for `n ≠ 0`. -/
def rubi08_06Rule015PolygammaClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi08_06Rule015PolygammaClosedFormNondegenerate"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:13"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.var "b") (.int (-1))))
  independent := ["n", "a", "b"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208000
  description := "RUBI 8.6 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:13" "8 Special functions/8.6 Gamma functions.m#13"

/-- The heads `rubi08_06Rule015PolygammaClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule015PolygammaClosedFormNondegenerate.heads : List HeadSemantics := rubi08_06Rule015PolygammaClosedForm.heads

/-- RUBI 8.6 #14 -/
def rubi08_06Rule016LinearPowerTimesPolygammaReduction : CalculusRule where
  id := "integration.rubi08_06Rule016LinearPowerTimesPolygammaReduction"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208001
  description := "RUBI 8.6 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:14" "8 Special functions/8.6 Gamma functions.m#14"

/-- The heads `rubi08_06Rule016LinearPowerTimesPolygammaReduction` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads : List HeadSemantics := [OSR.Heads.polyGamma]

/-- RUBI 8.6 #14 for `n ≠ 0`. -/
def rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate : CalculusRule where
  id := "integration.rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208001
  description := "RUBI 8.6 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:14" "8 Special functions/8.6 Gamma functions.m#14"

/-- The heads `rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate.heads : List HeadSemantics := rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads

/-- RUBI 8.6 #15 -/
def rubi08_06Rule017LinearPowerTimesPolygammaReduction : CalculusRule where
  id := "integration.rubi08_06Rule017LinearPowerTimesPolygammaReduction"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208002
  description := "RUBI 8.6 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:15" "8 Special functions/8.6 Gamma functions.m#15"

/-- The heads `rubi08_06Rule017LinearPowerTimesPolygammaReduction` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule017LinearPowerTimesPolygammaReduction.heads : List HeadSemantics := [OSR.Heads.polyGamma]

/-- RUBI 8.6 #16 -/
def rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated : CalculusRule where
  id := "integration.rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208003
  description := "RUBI 8.6 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:16" "8 Special functions/8.6 Gamma functions.m#16"

/-- The heads `rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated.heads : List HeadSemantics := [OSR.Heads.polyGamma]

/-- RUBI 8.6 #17 -/
def rubi08_06Rule019GammaPowerTimesPolygammaClosedForm : CalculusRule where
  id := "integration.rubi08_06Rule019GammaPowerTimesPolygammaClosedForm"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.int 0), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .mul (.pow (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1))))
  independent := ["a", "b", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208004
  description := "RUBI 8.6 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:17" "8 Special functions/8.6 Gamma functions.m#17"

/-- The heads `rubi08_06Rule019GammaPowerTimesPolygammaClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule019GammaPowerTimesPolygammaClosedForm.heads : List HeadSemantics := [OSR.Heads.gamma, OSR.Heads.polyGamma]

end

end OSR.Rubi
