module

public import OSR.Heads.AppellF1
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.3 (a+b x^n)^p (c+d x^n)^q: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.3 #51 -/
def rubi01_01_03_03Rule066TwoBinomialPowersClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_03Rule066TwoBinomialPowersClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:51"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.pow (.var "c") (.var "q"))) (.var "x")) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.int (-1)) (.var "q")), (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1))))])))
  independent := ["a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "n") (.int (-1)),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "q")) (.gt (.var "c") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201184
  description := "RUBI 1.1.3.3 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:51" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#51"

/-- The heads `rubi01_01_03_03Rule066TwoBinomialPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_03Rule066TwoBinomialPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.appellF1]

/-- RUBI 1.1.3.3 #51 for `p` and `q` that are not negative integers, off the poles. -/
def rubi01_01_03_03Rule066TwoBinomialPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule066TwoBinomialPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:51"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.pow (.var "c") (.var "q"))) (.var "x")) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.int (-1)) (.var "q")), (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1))))])))
  independent := ["a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "n") (.int (-1)),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "q")) (.gt (.var "c") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .or (.nint (.var "q")) (.ge (.var "q") (.int 0)),
    .or (.nint (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.gt (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.int 0))]
  priority := 201184
  description := "RUBI 1.1.3.3 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:51" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#51"

/-- The heads `rubi01_01_03_03Rule066TwoBinomialPowersClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_03Rule066TwoBinomialPowersClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_03_03Rule066TwoBinomialPowersClosedForm.heads

end

end OSR.Rubi
