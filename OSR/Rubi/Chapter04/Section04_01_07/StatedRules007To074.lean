module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.7 (d trig)^m (a+b (c sin)^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.7 #6 -/
def rubi04_01_07Rule007FunctionTimesPowerOfQuadraticBinomialInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_07Rule007FunctionTimesPowerOfQuadraticBinomialInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "a") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "e", "f", "p"]
  conditions := [.eq (.app2 .add (.var "a") (.var "b")) (.int 0),
    .int (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204380
  description := "RUBI 4.1.7 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:6" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#6"

/-- The heads `rubi04_01_07Rule007FunctionTimesPowerOfQuadraticBinomialInSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule007FunctionTimesPowerOfQuadraticBinomialInSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #7 -/
def rubi04_01_07Rule008FunctionTimesPowerOfQuadraticBinomialInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_07Rule008FunctionTimesPowerOfQuadraticBinomialInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.var "p"))))]
  independent := ["a", "b", "e", "f", "p"]
  conditions := [.eq (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204381
  description := "RUBI 4.1.7 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:7" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#7"

/-- The heads `rubi04_01_07Rule008FunctionTimesPowerOfQuadraticBinomialInSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule008FunctionTimesPowerOfQuadraticBinomialInSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #17 -/
def rubi04_01_07Rule040FunctionTimesSinPowerRewriting : CalculusRule where
  id := "integration.rubi04_01_07Rule040FunctionTimesSinPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["b", "c", "e", "f", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1))))) (.nint (.var "n"))),
    .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "n")) (.gt (.var "b") (.int 0)))]
  priority := 204413
  description := "RUBI 4.1.7 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:17" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#17"

/-- The heads `rubi04_01_07Rule040FunctionTimesSinPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule040FunctionTimesSinPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #19 -/
def rubi04_01_07Rule047PowerOfBinomialInSinUnevaluated : CalculusRule where
  id := "integration.rubi04_01_07Rule047PowerOfBinomialInSinUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))]
  independent := ["a", "b", "c", "e", "f", "n", "p"]
  conditions := [.or (.int (.var "p")) (.eq (.var "p") (.int (-1))),
    .or (.int (.var "p")) (.int (.var "n")),
    .or (.gt (.var "p") (.int 0)) (.eq (.var "p") (.int (-1))),
    .or (.gt (.var "p") (.int 0)) (.int (.var "n"))]
  priority := 204418
  description := "RUBI 4.1.7 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:19" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#19"

/-- The heads `rubi04_01_07Rule047PowerOfBinomialInSinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule047PowerOfBinomialInSinUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #21 -/
def rubi04_01_07Rule054SinPowerTimesPowerOfBinomialInSinUnevaluated : CalculusRule where
  id := "integration.rubi04_01_07Rule054SinPowerTimesPowerOfBinomialInSinUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p"))))]
  independent := ["e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.var "m"),
    .int (.var "p"),
    .or (.or (.eq (.var "n") (.int 4)) (.gt (.var "p") (.int 0))) (.eq (.var "p") (.int (-1))),
    .or (.or (.eq (.var "n") (.int 4)) (.gt (.var "p") (.int 0))) (.int (.var "n"))]
  priority := 204425
  description := "RUBI 4.1.7 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:21" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#21"

/-- The heads `rubi04_01_07Rule054SinPowerTimesPowerOfBinomialInSinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule054SinPowerTimesPowerOfBinomialInSinUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #22 -/
def rubi04_01_07Rule055SinPowerTimesPowerOfBinomialInSinUnevaluated : CalculusRule where
  id := "integration.rubi04_01_07Rule055SinPowerTimesPowerOfBinomialInSinUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 204426
  description := "RUBI 4.1.7 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:22" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#22"

/-- The heads `rubi04_01_07Rule055SinPowerTimesPowerOfBinomialInSinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule055SinPowerTimesPowerOfBinomialInSinUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #25 -/
def rubi04_01_07Rule062CosPowerTimesPowerOfBinomialInSinUnevaluated : CalculusRule where
  id := "integration.rubi04_01_07Rule062CosPowerTimesPowerOfBinomialInSinUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 204432
  description := "RUBI 4.1.7 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:25" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#25"

/-- The heads `rubi04_01_07Rule062CosPowerTimesPowerOfBinomialInSinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule062CosPowerTimesPowerOfBinomialInSinUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #27 -/
def rubi04_01_07Rule069TanPowerTimesPowerOfBinomialInSinUnevaluated : CalculusRule where
  id := "integration.rubi04_01_07Rule069TanPowerTimesPowerOfBinomialInSinUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 204439
  description := "RUBI 4.1.7 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:27" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#27"

/-- The heads `rubi04_01_07Rule069TanPowerTimesPowerOfBinomialInSinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule069TanPowerTimesPowerOfBinomialInSinUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #29 -/
def rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")]))]
  priority := 204441
  description := "RUBI 4.1.7 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:29" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#29"

/-- The heads `rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #30 -/
def rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")]))]
  priority := 204442
  description := "RUBI 4.1.7 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:30" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#30"

/-- The heads `rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #32 -/
def rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")]))]
  priority := 204444
  description := "RUBI 4.1.7 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:32" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#32"

/-- The heads `rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
