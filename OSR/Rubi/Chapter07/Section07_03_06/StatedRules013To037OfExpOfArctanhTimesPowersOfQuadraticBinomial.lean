module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter07.Section07_03_06.Lemmas.Exponential
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common -- shake: keep (Lean needs it here; no declaration says why)

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Rubi 7.3.6, release cell 18. -/
def rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:18"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.var "d") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "p")) (Section07_03_06.exponentialExpression (Toolkit.productExpression (.var "n") (Toolkit.hyperbolicArctangentExpression (Toolkit.productExpression (.var "a") (.var "x"))))))
  result := (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "a")) (.var "x"))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "n")) (Toolkit.powerExpression (.int (2)) (.int (-1)))))) (Toolkit.powerExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (.var "a") (.var "x"))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.var "n") (Toolkit.powerExpression (.int (2)) (.int (-1))))))))]
  substs := []
  independent := ["a", "c", "d", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0))]
  priority := 6781
  description := "Rubi 7.3.6 cell 18 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#18", license := some "MIT"}]}

/-- The heads `rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting` uses. -/
noncomputable def rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- Rubi 7.3.6, release cell 29. -/
def rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:29"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (.var "m")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.var "d") (Toolkit.powerExpression (.var "x") (.int (2))))) (.var "p"))) (Section07_03_06.exponentialExpression (Toolkit.productExpression (.var "n") (Toolkit.hyperbolicArctangentExpression (Toolkit.productExpression (.var "a") (.var "x"))))))
  result := (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (.var "m")) (Toolkit.powerExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "a")) (.var "x"))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "n")) (Toolkit.powerExpression (.int (2)) (.int (-1))))))) (Toolkit.powerExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (.var "a") (.var "x"))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.var "n") (Toolkit.powerExpression (.int (2)) (.int (-1))))))))]
  substs := []
  independent := ["a", "c", "d", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0))]
  priority := 6791
  description := "Rubi 7.3.6 cell 29 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#29", license := some "MIT"}]}

/-- The heads `rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting` uses. -/
noncomputable def rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:33"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int (2)) (.int (-1))))))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0))]
  independent := ["a", "c", "d", "n", "p"]
  priority := 6795
  description := "Integrate under the printed RUBI conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#33", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus

def rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:36"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int (2))) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "d") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.pow (.var "x") (.app2 .mul (.int (2)) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2)))) (.pow (.var "x") (.int (2))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.pow (.var "a") (.int (2))) (.var "d"))) (.int (0)), .int (.var "p")]
  independent := ["a", "c", "d", "n", "p", "u"]
  priority := 6798
  description := "Factor a reciprocal power under an inverse-angle exponential."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#36", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.3.3 #13 -/
def rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm : CalculusRule where
  id := "integration.rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  independent := ["n", "a", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .ne (.pow (.var "n") (.int 2)) (.int 1),
    .ne (.var "a") (.int 0)]
  priority := 207551
  description := "RUBI 7.3.3 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:13" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#13"

/-- The heads `rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm` uses. -/
noncomputable def rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #14 -/
def rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction : CalculusRule where
  id := "integration.rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.pow (.app2 .mul (.var "c") (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .nint (.var "n"),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2)))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 207552
  description := "RUBI 7.3.3 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:14" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#14"

/-- RUBI 7.3.3 #15 -/
def rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int (-1))))
  independent := ["n", "a", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 207553
  description := "RUBI 7.3.3 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:15" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#15"

/-- The heads `rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm` uses. -/
noncomputable def rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #16 -/
def rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.var "n"))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0))]
  priority := 207554
  description := "RUBI 7.3.3 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:16" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#16"

/-- The heads `rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting` uses. -/
noncomputable def rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #17 -/
def rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.var "n")) (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0))]
  priority := 207555
  description := "RUBI 7.3.3 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:17" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#17"

/-- The heads `rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting` uses. -/
noncomputable def rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #19 -/
def rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.var "n"))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .nint (.var "p"),
    .ge (.int 0) (.var "c"),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.int 0)]
  priority := 207557
  description := "RUBI 7.3.3 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:19" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#19"

/-- RUBI 7.3.3 #20 -/
def rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.var "n")) (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .nint (.var "p"),
    .ge (.int 0) (.var "c"),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]
  priority := 207558
  description := "RUBI 7.3.3 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:20" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#20"

/-- RUBI 7.3.3 #22 -/
def rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm : CalculusRule where
  id := "integration.rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:22"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "n")) (.var "x"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  independent := ["n", "a", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .ne (.pow (.var "n") (.int 2)) (.int 1),
    .ne (.var "d") (.int 0)]
  priority := 207560
  description := "RUBI 7.3.3 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:22" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#22"

/-- The heads `rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm` uses. -/
noncomputable def rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #23 -/
def rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction : CalculusRule where
  id := "integration.rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .nint (.var "n"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 207561
  description := "RUBI 7.3.3 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:23" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#23"

/-- RUBI 7.3.3 #24 -/
def rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm : CalculusRule where
  id := "integration.rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "n")) (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1))))
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .eq (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.int 0),
    .ne (.pow (.var "n") (.int 2)) (.int 1),
    .ne (.var "n") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207562
  description := "RUBI 7.3.3 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:24" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#24"

/-- The heads `rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm` uses. -/
noncomputable def rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #25 -/
def rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction : CalculusRule where
  id := "integration.rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.var "a")) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "d") (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .nint (.var "n"),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2)))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 207563
  description := "RUBI 7.3.3 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:25" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#25"

/-- RUBI 7.3.3 #26 -/
def rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.var "n"))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0))]
  priority := 207564
  description := "RUBI 7.3.3 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:26" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#26"

/-- The heads `rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting` uses. -/
noncomputable def rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #27 -/
def rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.var "n")) (.int (-1)))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0))]
  priority := 207565
  description := "RUBI 7.3.3 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:27" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#27"

/-- The heads `rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting` uses. -/
noncomputable def rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #29 -/
def rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.var "n"))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .nint (.var "p"),
    .ge (.int 0) (.var "c"),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.int 0)]
  priority := 207567
  description := "RUBI 7.3.3 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:29" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#29"

/-- RUBI 7.3.3 #30 -/
def rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.var "n")) (.int (-1)))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .nint (.var "p"),
    .ge (.int 0) (.var "c"),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]
  priority := 207568
  description := "RUBI 7.3.3 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:30" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#30"

/-- RUBI 7.3.3 #36 -/
def rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0)]
  priority := 207574
  description := "RUBI 7.3.3 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:36" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#36"

/-- The heads `rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
