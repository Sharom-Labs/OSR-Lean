module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.3.6 Exponentials of inverse hyperbolic tangent: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.3.3 #21 -/
def rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .or (.int (.var "p")) (.defined (.app1 .ln (.var "c"))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2))))]
  priority := 207559
  description := "RUBI 7.3.3 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:21" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#21"

/-- The heads `rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #31 -/
def rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .or (.int (.var "p")) (.defined (.app1 .ln (.var "c"))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2))))]
  priority := 207569
  description := "RUBI 7.3.3 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:31" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#31"

/-- The heads `rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #34 -/
def rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .or (.int (.var "p")) (.defined (.app1 .ln (.var "c"))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2))))]
  priority := 207572
  description := "RUBI 7.3.3 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:34" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#34"

/-- The heads `rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #75 -/
def rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:75"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0),
    .or (.int (.var "p")) (.defined (.app1 .ln (.var "c"))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  priority := 207617
  description := "RUBI 7.3.3 #75"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:75" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#75"

/-- The heads `rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
