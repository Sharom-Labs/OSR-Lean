module

public import OSR.Core.Calculus
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.3.3 #17 -/
def rubi01_03_03Rule022PowerOfXPowerSumRewriting : CalculusRule where
  id := "integration.rubi01_03_03Rule022PowerOfXPowerSumRewriting"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.var "p")) (.var "Fx"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.var "Fx")))]
  independent := ["a", "r", "b", "s", "c", "t", "p", "Fx"]
  conditions := [.nint (.var "p"),
    .gt (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0),
    .gt (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0),
    .or (.ne (.var "p") (.int 1)) (.ne (.var "Fx") (.int 1)),
    .ne (.var "a") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "s") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "t") (.int 0),
    .ne (.var "Fx") (.int 0)]
  priority := 203115
  description := "RUBI 1.3.3 #17"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:17" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#17"

/-- RUBI 1.3.3 #18 -/
def rubi01_03_03Rule023PowerOfXPowerSumRewriting : CalculusRule where
  id := "integration.rubi01_03_03Rule023PowerOfXPowerSumRewriting"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.app2 .mul (.var "d") (.pow (.var "x") (.var "q")))) (.var "p")) (.var "Fx"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.app2 .mul (.var "d") (.pow (.var "x") (.var "q")))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.var "Fx")))]
  independent := ["a", "r", "b", "s", "c", "t", "d", "q", "p", "Fx"]
  conditions := [.nint (.var "p"),
    .gt (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0),
    .gt (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0),
    .gt (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0),
    .or (.ne (.var "p") (.int 1)) (.ne (.var "Fx") (.int 1)),
    .ne (.var "a") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "s") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "t") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "Fx") (.int 0)]
  priority := 203116
  description := "RUBI 1.3.3 #18"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:18" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#18"

end

end OSR.Rubi
