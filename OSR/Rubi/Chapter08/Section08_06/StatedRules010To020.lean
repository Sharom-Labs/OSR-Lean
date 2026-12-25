module

public import OSR.Heads.Gamma
public import OSR.Heads.IncompleteGamma
public import OSR.Heads.PolyGamma
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.6 Gamma functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.6 #23 -/
def rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction : CalculusRule where
  id := "integration.rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.or (.int (.var "m")) (.int (.var "n")),
    .or (.int (.var "m")) (.gt (.var "n") (.int 0)),
    .or (.or (.int (.var "m")) (.gt (.var "n") (.int 0))) (.int (.var "n")),
    .or (.or (.gt (.var "m") (.int 0)) (.int (.var "n"))) (.int (.var "m")),
    .or (.gt (.var "m") (.int 0)) (.int (.var "n")),
    .or (.or (.gt (.var "m") (.int 0)) (.gt (.var "n") (.int 0))) (.int (.var "m")),
    .or (.or (.gt (.var "m") (.int 0)) (.gt (.var "n") (.int 0))) (.int (.var "n")),
    .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 207995
  description := "RUBI 8.6 #23"
  provenance := migratedListProvenance "rubi:8 Special functions/8.6 Gamma functions:23" "8 Special functions/8.6 Gamma functions.m#23"

/-- The heads `rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #24 -/
def rubi08_06Rule020GammaPowerTimesPolygammaClosedForm : CalculusRule where
  id := "integration.rubi08_06Rule020GammaPowerTimesPolygammaClosedForm"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 1))])) (.var "n")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.int 0), (.app2 .add (.var "c") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .mul (.pow (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 1))])) (.var "n")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1))))
  independent := ["a", "b", "n", "c"]
  conditions := [.eq (.var "c") (.app2 .add (.var "a") (.int 1)),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208005
  description := "RUBI 8.6 #24"
  provenance := migratedListProvenance "rubi:8 Special functions/8.6 Gamma functions:24" "8 Special functions/8.6 Gamma functions.m#24"

/-- The heads `rubi08_06Rule020GammaPowerTimesPolygammaClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule020GammaPowerTimesPolygammaClosedForm.heads : List HeadSemantics := [OSR.Heads.gamma, OSR.Heads.polyGamma]

end

end OSR.Rubi
