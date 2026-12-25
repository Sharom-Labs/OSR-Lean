module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

abbrev Section05_03_07.arctangentExpression := Expr.app1 .arctan

abbrev Section05_03_07.hyperbolicSecantExpression := Expr.app1 .sech

abbrev Section05_03_07.hyperbolicTangentExpression := Expr.app1 .tanh

abbrev Section05_03_07.hyperbolicCotangentExpression := Expr.app1 .coth

/-- Rubi 5.3.7 cell 46 from the 4.17.3.0 release. -/
def rubi05_03_07Rule046ArccotOfTanhReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule046ArccotOfTanhReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:46"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "b") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  conditions := [.or (.ne (.var "b") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.app1 .coth (.var "a")) (.int 2))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))) (.int 2)))]
  priority := 5794
  description := "Rubi 5.3.7 cell 46 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#46", license := some "MIT"}]}

/-- The heads `rubi05_03_07Rule046ArccotOfTanhReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule046ArccotOfTanhReduction.heads : List HeadSemantics := []

/-- Rubi 5.3.7 cell 48 from the 4.17.3.0 release. -/
def rubi05_03_07Rule048ArccotOfCothReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule048ArccotOfCothReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:48"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.var "x") (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  conditions := [.or (.ne (.var "b") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.app1 .tanh (.var "a")) (.int 2))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))) (.int 2)))]
  priority := 5796
  description := "Rubi 5.3.7 cell 48 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#48", license := some "MIT"}]}

/-- The heads `rubi05_03_07Rule048ArccotOfCothReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule048ArccotOfCothReduction.heads : List HeadSemantics := []

/-- Rubi 5.3.7 cell 50 from the 4.17.3.0 release. -/
def rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["e", "f", "m", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))) (.int 2)))]
  priority := 5798
  description := "Rubi 5.3.7 cell 50 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#50", license := some "MIT"}]}

/-- The heads `rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.heads : List HeadSemantics := []

/-- Rubi 5.3.7 cell 52 from the 4.17.3.0 release. -/
def rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:52"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["e", "f", "m", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))) (.int 2)))]
  priority := 5800
  description := "Rubi 5.3.7 cell 52 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#52", license := some "MIT"}]}

/-- The heads `rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus

/-- Rubi 5.3.7 cell 14 from the 4.17.3.0 release. -/
def rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:14"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))))) (.app2 .mul (.var "c") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))) (.int 2)))]
  priority := 5762
  description := "Rubi 5.3.7 cell 14 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#14", license := some "MIT"}]}

/-- The heads `rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

/-- Rubi 5.3.7, release cell 22. -/
def rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:22"
  x := "x"
  shape := .antideriv
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "c") (.var "x")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.powerExpression (Toolkit.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "c") (.var "x")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (Toolkit.sumExpression (.var "m") (.int (1))))) (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (Toolkit.sumExpression (.var "m") (.int (1)))) (.int (-1))))
  integrals := []
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (Toolkit.sumExpression (.var "b") (Toolkit.powerExpression (.var "c") (.int (2)))) (.int (0)), .ne (.var "m") (.int (-1))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))) (.int 2)))]
  priority := 5770
  description := "Rubi 5.3.7 cell 22 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#22", license := some "MIT"}]}

/-- The heads `rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus


/-- Rubi 5.3.7 cell 2 from the 4.17.3.0 release. -/
def rubi05_03_07Rule002ArccotOfBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule002ArccotOfBinomialReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:2"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.or (.ne (.var "b") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.var "a") (.int (-2)))) (.int 0)),
    .or (.ne (.var "n") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-2)))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))) (.int 2)))]
  priority := 5750
  description := "Rubi 5.3.7 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#2", license := some "MIT"}]}

/-- The heads `rubi05_03_07Rule002ArccotOfBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule002ArccotOfBinomialReduction.heads : List HeadSemantics := []

/-- Rubi 5.3.7, release cell 24. -/
def rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:24"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Section05_03_07.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "c") (.var "x")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Section05_03_07.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "c") (.var "x")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (Toolkit.sumExpression (.var "b") (Toolkit.powerExpression (.var "c") (.int (2)))) (.int (0)), .eq (Toolkit.sumExpression (Toolkit.productExpression (.var "b") (.var "d")) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "a")) (.var "e"))) (.int (0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))) (.int 2)))]
  priority := 5772
  description := "Rubi 5.3.7 cell 24 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#24", license := some "MIT"}]}

/-- The heads `rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting : CalculusRule where
  id := "integration.rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app1 .arctan (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arctan (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1))))) (.int (-1)))) (.var "m"))))]
  conditions := [.ne (.var "u") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "m") (.int 0)]
  independent := ["a", "b", "c", "m", "n", "u"]
  priority := 5759
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:17"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int (2)))) (.int (0)), .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "m"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2)))]
  priority := 5765
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#17", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

def rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:49"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .sech (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x"))))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "e", "f", "m"]
  priority := 5797
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#49", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting : CalculusRule where
  id := "integration.rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.int (-1)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arctan (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1)))))) (.var "m"))))]
  conditions := []
  independent := ["a", "b", "c", "m", "n", "u"]
  priority := 5760
  description := "Normalize the reciprocal argument of the inverse function inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open Calculus

/-- RUBI 5.3.7, source rule 59 (OSR legacy ID) -/
def rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 105667
  description := "RUBI 5.3.7, source rule 59 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromIntegrationRulesRevisionAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:59"
    "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#59" "4.16.1"

/-- The heads `rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.7, source rule 61 (OSR legacy ID) -/
def rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 105669
  description := "RUBI 5.3.7, source rule 61 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromIntegrationRulesRevisionAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:61"
    "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#61" "4.16.1"

/-- The heads `rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.7 #19: logarithm of arctangent -/
def rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app1 .ln (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))))
  independent := ["a", "b", "c"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))), (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2)))]
  priority := 73110
  description := "RUBI 5.3.7 #19: logarithm of arctangent"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:19", revision := some "441af08fa2c31283f3f8084d4a46e417d87744ab", license := some "MIT" },
    { name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#19", revision := some "61e9c18ea248061cd83c67882f7c91a73cef912d", license := some "MIT" }] }

/-- The heads `rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.7 #15 -/
def rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2)))]
  priority := 9712
  description := "RUBI 5.3.7 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:15" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#15"

/-- The heads `rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.7 #17 -/
def rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9713
  description := "RUBI 5.3.7 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:17" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#17"

/-- RUBI 5.3.7 #21 -/
def rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.pow (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2)))]
  priority := 9714
  description := "RUBI 5.3.7 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:21" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#21"

/-- The heads `rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads : List HeadSemantics := []

/-- RUBI 5.3.7 #47 -/
def rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))]
  priority := 9715
  description := "RUBI 5.3.7 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:47" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#47"

/-- The heads `rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.7 #49 -/
def rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))]
  priority := 9716
  description := "RUBI 5.3.7 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:49" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#49"

/-- The heads `rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.7 #1 -/
def rubi05_03_07Rule001ArctanOfBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule001ArctanOfBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:1"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.or (.ne (.var "b") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.int 0)),
    .or (.ne (.var "n") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.app2 .add (.var "a") (.var "b")) (.int 2))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2)))]
  priority := 10704
  description := "RUBI 5.3.7 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:1" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#1"

/-- The heads `rubi05_03_07Rule001ArctanOfBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule001ArctanOfBinomialReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section05_03_07.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- RUBI 5.3.7 #43 -/
def rubi05_03_07Rule045ArctanOfTanhReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule045ArctanOfTanhReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:43"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  conditions := [.or (.ne (.var "b") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.app1 .tanh (.var "a")) (.int 2))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))]
  priority := 11001
  description := "RUBI 5.3.7 #43"
  provenance := Section05_03_07.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:43" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#43"

/-- The heads `rubi05_03_07Rule045ArctanOfTanhReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule045ArctanOfTanhReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.7 #45 -/
def rubi05_03_07Rule047ArctanOfCothReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule047ArctanOfCothReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:45"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "b") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  conditions := [.or (.ne (.var "b") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.app1 .coth (.var "a")) (.int 2))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))]
  priority := 11002
  description := "RUBI 5.3.7 #45"
  provenance := Section05_03_07.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:45" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#45"

/-- The heads `rubi05_03_07Rule047ArctanOfCothReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule047ArctanOfCothReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.7 #13 -/
def rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:13"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2)))]
  priority := 11103
  description := "RUBI 5.3.7 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:13" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#13"

/-- The heads `rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.7 #23 -/
def rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2)))]
  priority := 11835
  description := "RUBI 5.3.7 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:23" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#23"

/-- The heads `rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.7 #18 -/
def rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))) (.int 2)))]
  priority := 17269
  description := "RUBI 5.3.7 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:18" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#18"

/-- The heads `rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.7 #16 -/
def rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))) (.app1 .ln (.var "x"))) (.app2 .mul (.var "c") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))) (.int 2)))]
  priority := 17271
  description := "RUBI 5.3.7 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:16" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#16"

/-- The heads `rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.heads : List HeadSemantics := []

end

section
open Calculus

/-- RUBI 5.3.7, source rule 51 (OSR legacy ID) -/
def rubi05_03_07Rule053ArctanOfLinearInTanhReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule053ArctanOfLinearInTanhReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:51"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 105659
  description := "RUBI 5.3.7, source rule 51 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:51"
    "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#51" "4.16.1"

/-- The heads `rubi05_03_07Rule053ArctanOfLinearInTanhReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule053ArctanOfLinearInTanhReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.7, source rule 53 (OSR legacy ID) -/
def rubi05_03_07Rule055ArctanOfLinearInCothReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule055ArctanOfLinearInCothReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:53"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 105661
  description := "RUBI 5.3.7, source rule 53 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:53"
    "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#53" "4.16.1"

/-- The heads `rubi05_03_07Rule055ArctanOfLinearInCothReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule055ArctanOfLinearInCothReduction.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 5.3.7 #5 -/
def rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.ne (.var "b") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.int 0)),
    .or (.ne (.var "n") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.app2 .add (.var "a") (.var "b")) (.int 2))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2)))]
  priority := 206447
  description := "RUBI 5.3.7 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:5" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#5"

/-- The heads `rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.7 #6 -/
def rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.ne (.var "b") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.var "a") (.int (-2)))) (.int 0)),
    .or (.ne (.var "n") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-2)))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))) (.int 2)))]
  priority := 206448
  description := "RUBI 5.3.7 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:6" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#6"

/-- The heads `rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.7 #20 -/
def rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.app1 .ln (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))))))
  independent := ["a", "b", "c"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))) (.int 2)))]
  priority := 206462
  description := "RUBI 5.3.7 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:20" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#20"

/-- The heads `rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm.heads : List HeadSemantics := []

/-- RUBI 5.3.7 #25 -/
def rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion : CalculusRule where
  id := "integration.rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.app1 .arctan (.app2 .add (.var "v") (.app2 .mul (.var "s") (.app2 .root (.var "w") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.var "s")) (.pow (.int 4) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.var "u")),
    ("I2", (.app2 .mul (.var "u") (.app1 .arctan (.var "v"))))]
  independent := ["u", "v", "s", "w"]
  conditions := [.eq (.pow (.var "s") (.int 2)) (.int 1),
    .eq (.var "w") (.app2 .add (.pow (.var "v") (.int 2)) (.int 1))]
  priority := 206467
  description := "RUBI 5.3.7 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:25" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#25"

/-- RUBI 5.3.7 #26 -/
def rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion : CalculusRule where
  id := "integration.rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.app1 .arctan (.pow (.app2 .add (.var "v") (.app2 .mul (.var "s") (.app2 .root (.var "w") (.int 2)))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.var "s")) (.pow (.int 4) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.var "u")),
    ("I2", (.app2 .mul (.var "u") (.app1 .arctan (.var "v"))))]
  independent := ["u", "v", "s", "w"]
  conditions := [.eq (.pow (.var "s") (.int 2)) (.int 1),
    .eq (.var "w") (.app2 .add (.pow (.var "v") (.int 2)) (.int 1))]
  priority := 206468
  description := "RUBI 5.3.7 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:26" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#26"

/-- RUBI 5.3.7 #52 -/
def rubi05_03_07Rule054ArccotOfLinearInTanhReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule054ArccotOfLinearInTanhReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:52"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.var "b") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206496
  description := "RUBI 5.3.7 #52"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:52" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#52"

/-- The heads `rubi05_03_07Rule054ArccotOfLinearInTanhReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule054ArccotOfLinearInTanhReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.7 #54 -/
def rubi05_03_07Rule056ArccotOfLinearInCothReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule056ArccotOfLinearInCothReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:54"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.var "b") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206498
  description := "RUBI 5.3.7 #54"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:54" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#54"

/-- The heads `rubi05_03_07Rule056ArccotOfLinearInCothReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule056ArccotOfLinearInCothReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.7 #60 -/
def rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206504
  description := "RUBI 5.3.7 #60"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:60" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#60"

/-- The heads `rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.7 #62 -/
def rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction : CalculusRule where
  id := "integration.rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206506
  description := "RUBI 5.3.7 #62"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:62" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#62"

/-- The heads `rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction.heads : List HeadSemantics := []

end

end OSR.Rubi
