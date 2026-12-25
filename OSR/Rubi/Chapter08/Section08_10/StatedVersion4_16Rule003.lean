module

public import OSR.Heads.BesselJ
public import OSR.Heads.Gamma
public import OSR.Heads.HypergeometricPFQ
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.10 Bessel functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.10 #3 -/
def rubi08_10Version4_16Rule003BesselJClosedForm : CalculusRule where
  id := "integration.rubi08_10Version4_16Rule003BesselJClosedForm"; legacyId := some "rubi:8 Special functions/8.10 Bessel functions:3"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "BesselJ"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.var "n") (.int 3)) (.pow (.int 2) (.int (-1)))), (.app2 .add (.var "n") (.int 1)), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 4) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "n")) (.var "b")) (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.app2 .add (.var "n") (.int 2))]))) (.int (-1))))
  independent := ["n", "a", "b"]
  conditions := [.ne (.var "b") (.int 0),
    .or (.nint (.var "n")) (.ge (.var "n") (.int 0))]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 208088
  description := "RUBI 8.10 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.10 Bessel functions:3" "8 Special functions/8.10 Bessel functions.m#3"

/-- The heads `rubi08_10Version4_16Rule003BesselJClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_10Version4_16Rule003BesselJClosedForm.heads : List HeadSemantics := [OSR.Heads.gamma, OSR.Heads.besselJ, OSR.Heads.hypergeometricPFQ]

end

end OSR.Rubi
