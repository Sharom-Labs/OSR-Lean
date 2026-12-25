module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.3: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.3.3 #16 -/
def rubi01_03_03Rule021PowerOfXPowerSumRewriting : CalculusRule where
  id := "integration.rubi01_03_03Rule021PowerOfXPowerSumRewriting"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "p")) (.var "Fx"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.var "Fx")))]
  independent := ["a", "r", "b", "s", "p", "Fx"]
  conditions := [.ne (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))))))]
  priority := 203114
  description := "RUBI 1.3.3 #16"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:16" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#16"

noncomputable def rubi01_03_03Rule021PowerOfXPowerSumRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
