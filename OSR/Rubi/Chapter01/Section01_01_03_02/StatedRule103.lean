module

public import OSR.Heads.Hypergeometric2F1
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.2 (c x)^m (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.2 #80 -/
def rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:80"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))), (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 1)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1))))])))
  independent := ["c", "m", "a", "b", "n", "p"]
  conditions := [.or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .ne (.var "a") (.int 0),
    .or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0)),
    .ne (.var "n") (.int 0)]
  priority := 201128
  description := "RUBI 1.1.3.2 #80"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:80" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#80"

/-- The heads `rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

end

end OSR.Rubi
