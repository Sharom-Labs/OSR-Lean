module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 2.1 #11 -/
def rubi02_01Version4_16Rule011FunctionPowerTimesPowerOfBinomialInExpUnevaluated : CalculusRule where
  id := "integration.rubi02_01Version4_16Rule011FunctionPowerTimesPowerOfBinomialInExpUnevaluated"; legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["m", "a", "b", "F", "g", "v0", "v1", "n", "p"]
  conditions := [.int (.var "m"),
    .ne (.var "v1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203304
  description := "RUBI 2.1 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:11" "2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m#11"

/-- The heads `rubi02_01Version4_16Rule011FunctionPowerTimesPowerOfBinomialInExpUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi02_01Version4_16Rule011FunctionPowerTimesPowerOfBinomialInExpUnevaluated.heads : List HeadSemantics := []

/-- RUBI 2.1 #14 -/
def rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting : CalculusRule where
  id := "integration.rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting"; legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "k")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "k")) (.var "m")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "k") (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "k") (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "k", "m", "a", "b", "F", "g", "v0", "v1", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "v1") (.int 0),
    .nint (.var "m")]
  offCutComplex := [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]
  priority := 203306
  description := "RUBI 2.1 #14"
  provenance := migratedListProvenance "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:14" "2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m#14"

/-- The heads `rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting` uses, with their registered meanings. -/
noncomputable def rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
