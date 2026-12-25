module

public import OSR.Heads.Hypergeometric2F1
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.3 (a+b x^n)^p (c+d x^n)^q: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.3 #6 -/
def rubi01_01_03_03Rule008TwoBinomialPowersClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_03Rule008TwoBinomialPowersClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.var "x")) (.pow (.app2 .mul (.pow (.var "c") (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.var "n"))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int (-1))))])))
  independent := ["a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201152
  description := "RUBI 1.1.3.3 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:6" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#6"

/-- The heads `rubi01_01_03_03Rule008TwoBinomialPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- RUBI 1.1.3.3 #6 for `n > 0` and `(b c - a d)/a > 0`. -/
def rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.var "x")) (.pow (.app2 .mul (.pow (.var "c") (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.var "n"))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int (-1))))])))
  independent := ["a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .gt (.var "n") (.int 0),
    .nint (.pow (.var "n") (.int (-1))),
    .or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.nint (.var "n")),
    .gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 201152
  description := "RUBI 1.1.3.3 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:6" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#6"

/-- The heads `rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.heads

/-- RUBI 1.1.3.3 #7 -/
def rubi01_01_03_03Rule009TwoBinomialPowersClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_03Rule009TwoBinomialPowersClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int (-1)))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.var "n"))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int (-1))))])))
  independent := ["a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201153
  description := "RUBI 1.1.3.3 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:7" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#7"

/-- The heads `rubi01_01_03_03Rule009TwoBinomialPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- RUBI 1.1.3.3 #7 for `n > 0` and `c/a > 0`. -/
def rubi01_01_03_03Rule009TwoBinomialPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule009TwoBinomialPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int (-1)))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.var "n"))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int (-1))))])))
  independent := ["a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .gt (.var "n") (.int 0),
    .nint (.var "p"),
    .nint (.var "q"),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 201153
  description := "RUBI 1.1.3.3 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:7" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#7"

/-- The heads `rubi01_01_03_03Rule009TwoBinomialPowersClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_03Rule009TwoBinomialPowersClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.heads

end

end OSR.Rubi
