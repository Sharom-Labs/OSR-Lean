module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.3.3: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.3.3 #47 -/
def rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "nn")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "nn")))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n"))) (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1))))) (.app2 .mul (.int (-1)) (.var "q")))))]
  independent := ["e", "m", "c", "d", "n", "q", "a", "b", "nn", "p"]
  conditions := [.or (.int (.var "m")) (.or (.defined (.app1 .ln (.var "e"))) (.nint (.var "n"))),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [(.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]
  offCutComplex := [(.var "x")]
  priority := 203096
  description := "RUBI 1.3.3 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:47" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#47"

/-- The heads `rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
