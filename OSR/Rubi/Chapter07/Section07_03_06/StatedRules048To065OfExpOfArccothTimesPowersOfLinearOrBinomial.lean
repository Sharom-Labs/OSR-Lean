module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter07.Section07_03_06.Lemmas.Exponential
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

abbrev Section07_03_06.rootExpression := Expr.app2 .root

end

section
open OSR OSR.Calculus

/-- Rubi 7.3.6, release cell 48. -/
def rubi07_03_06Rule048ExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule048ExpOfArccothSubstitution"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:48"
  x := "x"
  shape := .antiderivSubst
  body := (Section07_03_06.exponentialExpression (Toolkit.productExpression (.var "n") (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "a") (.var "x")) (.int (-1))))))
  result := (Toolkit.productExpression (.int (-1)) (.var "I1"))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (.var "x") (Toolkit.powerExpression (.var "a") (.int (-1))))) (Toolkit.productExpression (Toolkit.sumExpression (.var "n") (.int (1))) (Toolkit.powerExpression (.int (2)) (.int (-1))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (.int (2))) (Toolkit.powerExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "x")) (Toolkit.powerExpression (.var "a") (.int (-1))))) (Toolkit.productExpression (Toolkit.sumExpression (.var "n") (Toolkit.productExpression (.int (-1)) (.int (1)))) (Toolkit.powerExpression (.int (2)) (.int (-1)))))) (Section07_03_06.rootExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.powerExpression (.var "x") (.int (2)))) (Toolkit.powerExpression (Toolkit.powerExpression (.var "a") (.int (2))) (.int (-1))))) (.int (2)))) (.int (-1)))))]
  substs := [("I1",(Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.var "x") (.int (-1)))))]
  independent := ["a", "n"]
  conditions := []
  priority := 6809
  description := "Rubi 7.3.6 cell 48 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#48", license := some "MIT"}]}

/-- The heads `rubi07_03_06Rule048ExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_06Rule048ExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- Rubi 7.3.6, release cell 49. -/
def rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:49"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (.var "m")) (Section07_03_06.exponentialExpression (Toolkit.productExpression (.var "n") (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "a") (.var "x")) (.int (-1)))))))
  result := (Toolkit.productExpression (.int (-1)) (.var "I1"))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (.var "x") (Toolkit.powerExpression (.var "a") (.int (-1))))) (Toolkit.productExpression (Toolkit.sumExpression (.var "n") (.int (1))) (Toolkit.powerExpression (.int (2)) (.int (-1))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (Toolkit.sumExpression (.var "m") (.int (2)))) (Toolkit.powerExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "x")) (Toolkit.powerExpression (.var "a") (.int (-1))))) (Toolkit.productExpression (Toolkit.sumExpression (.var "n") (Toolkit.productExpression (.int (-1)) (.int (1)))) (Toolkit.powerExpression (.int (2)) (.int (-1)))))) (Section07_03_06.rootExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.powerExpression (.var "x") (.int (2)))) (Toolkit.powerExpression (Toolkit.powerExpression (.var "a") (.int (2))) (.int (-1))))) (.int (2)))) (.int (-1)))))]
  substs := [("I1",(Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.var "x") (.int (-1)))))]
  independent := ["a", "m", "n"]
  conditions := []
  priority := 6810
  description := "Rubi 7.3.6 cell 49 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#49", license := some "MIT"}]}

/-- The heads `rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus

/-- Rubi 7.3.6, release cell 61. -/
def rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:61"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.var "d") (Toolkit.powerExpression (.var "x") (.int (-1))))) (.var "p")) (Section07_03_06.exponentialExpression (Toolkit.productExpression (.var "n") (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "a") (.var "x")) (.int (-1)))))))
  result := (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.powerExpression (.var "c") (.var "n"))) (.var "I1"))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.var "d") (.var "x"))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.int (-1)) (.var "n")))) (Toolkit.powerExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.powerExpression (.var "x") (.int (2)))) (Toolkit.powerExpression (Toolkit.powerExpression (.var "a") (.int (2))) (.int (-1))))) (Toolkit.productExpression (.var "n") (Toolkit.powerExpression (.int (2)) (.int (-1)))))) (Toolkit.powerExpression (Toolkit.powerExpression (.var "x") (.int (2))) (.int (-1)))))]
  substs := [("I1",(Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.var "x") (.int (-1)))))]
  independent := ["a", "c", "d", "n", "p"]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .or (.int (.var "n")) (.gt (.var "c") (.int 0))]
  priority := 6822
  description := "Rubi 7.3.6 cell 61 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#61", license := some "MIT"}]}

/-- The heads `rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.3.3 #48 -/
def rubi07_03_06Rule050ExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule050ExpOfArccothSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:48"
  shape := .antiderivSubst; x := "x"
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["n", "a"]
  conditions := []
  priority := 207586
  description := "RUBI 7.3.3 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:48" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#48"

/-- The heads `rubi07_03_06Rule050ExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_06Rule050ExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #49 -/
def rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:49"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "n", "a"]
  conditions := []
  priority := 207587
  description := "RUBI 7.3.3 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:49" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#49"

/-- The heads `rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.6 #52 -/
def rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:52"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "m", "n", "a"]
  conditions := []
  offCutComplex := [(.var "x")]
  priority := 207588
  description := "Rubi 4.17.3.0 7.3.6 #52"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#52"

/-- The heads `rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitution` uses, with their registered meanings. -/
noncomputable def rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.6 #53 -/
def rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:53"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "m", "n", "a"]
  conditions := []
  offCutComplex := [(.var "x")]
  priority := 207589
  description := "Rubi 4.17.3.0 7.3.6 #53"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#53"

/-- The heads `rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitution` uses, with their registered meanings. -/
noncomputable def rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.6 #54 -/
def rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:54"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.var "x") (.app2 .add (.var "p") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0),
    .int (.var "p"),
    .or (.int (.var "n")) (.gt (.var "d") (.int 0))]
  priority := 207590
  description := "Rubi 4.17.3.0 7.3.6 #54"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#54"

/-- The heads `rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.6 #55 -/
def rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:55"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.var "p"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.var "x") (.app2 .add (.var "p") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.int (.var "p"),
    .ne (.var "d") (.int 0)]
  priority := 207591
  description := "Rubi 4.17.3.0 7.3.6 #55"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#55"

/-- The heads `rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.6 #56 -/
def rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm : CalculusRule where
  id := "integration.rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:56"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0),
    .eq (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "p") (.int (-1))]
  priority := 207592
  description := "Rubi 4.17.3.0 7.3.6 #56"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#56"

/-- The heads `rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm` uses. -/
noncomputable def rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.6 #57 -/
def rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:57"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.var "x") (.app2 .add (.var "p") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 207593
  description := "Rubi 4.17.3.0 7.3.6 #57"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#57"

/-- The heads `rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution` uses, with their registered meanings. -/
noncomputable def rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.6 #58 -/
def rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:58"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0),
    .int (.var "p"),
    .or (.int (.var "n")) (.gt (.var "d") (.int 0))]
  priority := 207594
  description := "Rubi 4.17.3.0 7.3.6 #58"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#58"

/-- The heads `rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.6 #59 -/
def rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:59"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.var "p"))) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "c", "d", "p", "n", "a"]
  conditions := [.int (.var "p"),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 207595
  description := "Rubi 4.17.3.0 7.3.6 #59"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#59"

/-- The heads `rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution` uses, with their registered meanings. -/
noncomputable def rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.6 #60 -/
def rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:60"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.app2 .add (.var "m") (.var "p")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 207596
  description := "Rubi 4.17.3.0 7.3.6 #60"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#60"

/-- The heads `rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution` uses, with their registered meanings. -/
noncomputable def rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #57 -/
def rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:57"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "p"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0)]
  priority := 207598
  description := "RUBI 7.3.3 #57"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:57" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#57"

/-- The heads `rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.6 #63 -/
def rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:63"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .or (.int (.var "n")) (.gt (.var "c") (.int 0))]
  priority := 207599
  description := "Rubi 4.17.3.0 7.3.6 #63"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#63"

/-- The heads `rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #58 -/
def rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:58"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "p"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0)]
  priority := 207600
  description := "RUBI 7.3.3 #58"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:58" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#58"

/-- The heads `rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #59 -/
def rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:59"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "p"))) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0)]
  priority := 207601
  description := "RUBI 7.3.3 #59"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:59" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#59"

/-- The heads `rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
