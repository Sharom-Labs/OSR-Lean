module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.3.3 Miscellaneous algebraic functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.3 #46 -/
def rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "nn")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "nn")))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n"))) (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1))))) (.app2 .mul (.int (-1)) (.var "q")))))]
  independent := ["c", "d", "n", "q", "a", "b", "nn", "p"]
  conditions := [.nint (.var "p"),
    .int (.var "q"),
    .gt (.int 0) (.var "q"),
    .int (.fn "j" (.args [(.var "nn"), (.var "n")])),
    .gt (.fn "j" (.args [(.var "nn"), (.var "n")])) (.int 0),
    .eq (.var "nn") (.app2 .mul (.pow (.int 2) (.fn "j" (.args [(.var "nn"), (.var "n")]))) (.var "n")),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "nn") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n"))))]
  priority := 203095
  description := "RUBI 1.3.3 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:46" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#46"

/-- The heads `rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
