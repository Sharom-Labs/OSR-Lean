module

public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
public import OSR.Rubi.Chapter03.Section03_05.StatedRules020To040AndUnreleasedRules041To043
public import OSR.Rubi.Chapter03.Section03_05.StatedRule044
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
public import OSR.Toolkit.Nonconstant
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: variants

Over ℝ, the logarithms in the results are taken of absolute values, so that they have a real value wherever the
integrand has one. Over ℂ, the rules with an arbitrary function in a logarithm hold off the branch cut for functions that
are not constant. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.5 #2 with the logarithm of an absolute value. -/
def rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedFormRealForm : CalculusRule where
  id := "integration.rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedFormRealForm"; legacyId := some s!"{Section03_05.rubiSourceSection}:2"; shape := .antideriv
  x := "x"
  body := Toolkit.productExpression Section03_05.aPlusBTimesLogOfCTimesLogPowerP (Toolkit.reciprocalExpression Toolkit.variableX)
  result := Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression Toolkit.logarithmOfDTimesXPowerN Section03_05.aPlusBTimesLogOfCTimesLogPowerP) (Toolkit.reciprocalExpression (Toolkit.variableExpression "n")))
    (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "p")) (Toolkit.logarithmExpression (.app1 .abs Toolkit.variableX)))
  conditions := [.ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "n", "p"]; priority := 40
  description := "Antiderivative of (a + b log(c log(d x^n)^p))/x"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi s!"{Section03_05.rubiSourceSection}:2" "3 Logarithms/3.5 Miscellaneous logarithms.m#2"

/-- The heads `rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedFormRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedFormRealForm.heads : List HeadSemantics := []

/-- RUBI 3.5 #8 with the logarithm of an absolute value. -/
def rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReductionRealForm : CalculusRule where
  id := "integration.rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReductionRealForm"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "n", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 5620
  description := "RUBI 3.5 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:8" "3 Logarithms/3.5 Miscellaneous logarithms.m#8"

/-- The heads `rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReductionRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReductionRealForm.heads : List HeadSemantics := []

/-- RUBI 3.5 #14 with the logarithm of an absolute value. -/
def rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm : CalculusRule where
  id := "integration.rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.int (-1))),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 3830
  description := "RUBI 3.5 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:14" "3 Logarithms/3.5 Miscellaneous logarithms.m#14"

/-- The heads `rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm.heads : List HeadSemantics := []

/-- RUBI 3.5 #17 with the logarithm of an absolute value. -/
def rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedFormRealForm : CalculusRule where
  id := "integration.rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedFormRealForm"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "m", "n", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.int (-1))),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 3850
  description := "RUBI 3.5 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:17" "3 Logarithms/3.5 Miscellaneous logarithms.m#17"

/-- The heads `rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedFormRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedFormRealForm.heads : List HeadSemantics := []

/-- RUBI 3.5 #18 with the logarithm of an absolute value. -/
def rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm : CalculusRule where
  id := "integration.rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "u") (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1)))))]
  independent := ["u", "d", "m", "e", "c", "n", "r", "a", "b", "q"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.int (-1))),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203743
  description := "RUBI 3.5 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:18" "3 Logarithms/3.5 Miscellaneous logarithms.m#18"

/-- The heads `rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm.heads : List HeadSemantics := []

/-- RUBI 3.5 #19 with the logarithm of an absolute value. -/
def rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm : CalculusRule where
  id := "integration.rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q")))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.int (-1))),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 3860
  description := "RUBI 3.5 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:19" "3 Logarithms/3.5 Miscellaneous logarithms.m#19"

/-- The heads `rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm.heads : List HeadSemantics := []

/-- RUBI 3.5 #26 with the logarithm of an absolute value. -/
def rubi03_05Rule033LogOfFunctionOverLinearReductionRealForm : CalculusRule where
  id := "integration.rubi03_05Rule033LogOfFunctionOverLinearReductionRealForm"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0)]
  priority := 203751
  description := "RUBI 3.5 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:26" "3 Logarithms/3.5 Miscellaneous logarithms.m#26"

/-- The heads `rubi03_05Rule033LogOfFunctionOverLinearReductionRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule033LogOfFunctionOverLinearReductionRealForm.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.differentiable]

/-- RUBI 3.5 #5 with the logarithm of an absolute value. -/
def rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionRealForm : CalculusRule where
  id := "integration.rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionRealForm"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "n", "d", "e"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0)]
  priority := 203725
  description := "RUBI 3.5 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:5" "3 Logarithms/3.5 Miscellaneous logarithms.m#5"

/-- The heads `rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionRealForm.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.derivative]

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- `rubi03_05Rule035LogOfFunctionOverQuadraticByParts` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi03_05Rule035LogOfFunctionOverQuadraticByPartsNonconstantFunction : CalculusRule := {rubi03_05Rule035LogOfFunctionOverQuadraticByParts with
  id := rubi03_05Rule035LogOfFunctionOverQuadraticByParts.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule035LogOfFunctionOverQuadraticByParts.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.app2 .mul (.fn "u" (.args [.var "x"])) (.app2 .add (.app2 .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var "Qx2") (.pow (.var "x") (.int 2))))) (.int (-1))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

/-- The heads `rubi03_05Rule035LogOfFunctionOverQuadraticByPartsNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule035LogOfFunctionOverQuadraticByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- `rubi03_05Rule037FunctionTimesLogOfFunctionByParts` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi03_05Rule037FunctionTimesLogOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi03_05Rule037FunctionTimesLogOfFunctionByParts with
  id := rubi03_05Rule037FunctionTimesLogOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule037FunctionTimesLogOfFunctionByParts.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.app2 .add (.fn "v" (.args [.var "x"])) (.pow (.fn "u" (.args [.var "x"])) (.int (-1)))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

/-- The heads `rubi03_05Rule037FunctionTimesLogOfFunctionByPartsNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule037FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- `rubi03_05Rule038FunctionTimesLogOfFunctionByParts` over ℂ, off the branch cut, where the inner function is not constant. -/
def rubi03_05Rule038FunctionTimesLogOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi03_05Rule038FunctionTimesLogOfFunctionByParts with
  id := rubi03_05Rule038FunctionTimesLogOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule038FunctionTimesLogOfFunctionByParts.conditions ++ predicateConditionsOnFunctions [Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.app2 .add (.fn "v" (.args [.var "x"])) (.pow (.fn "u" (.args [.var "x"])) (.int (-1)))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

/-- The heads `rubi03_05Rule038FunctionTimesLogOfFunctionByPartsNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule038FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- `rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts with
  id := rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.app2 .add (.fn "v" (.args [.var "x"])) (.pow (.fn "u" (.args [.var "x"])) (.int (-1)))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

/-- The heads `rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- `rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts` over ℂ, off the branch cut, where the inner function is not constant. -/
def rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts with
  id := rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.conditions ++ predicateConditionsOnFunctions [Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.app2 .add (.fn "v" (.args [.var "x"])) (.pow (.fn "u" (.args [.var "x"])) (.int (-1)))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

/-- The heads `rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- `rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts` over ℂ, off the branch cuts, where the inner functions are differentiable and not constant. -/
def rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts with
  id := rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.app2 .add (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.fn "v" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))) (.int (-1))))),
      ((.fn "w" (.args [.var "x"])), (.app2 .add (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.fn "v" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))) (.int (-1)))))]
  offCutComplex := [(.fn "v" (.args [.var "x"])), (.fn "w" (.args [.var "x"]))]}

/-- The heads `rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- `rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts` over ℂ, off the branch cuts, where the inner functions are differentiable and not constant. -/
def rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts with
  id := rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.app2 .add (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.fn "v" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))) (.int (-1))))),
      ((.fn "w" (.args [.var "x"])), (.app2 .add (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.fn "v" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))) (.int (-1)))))]
  offCutComplex := [(.fn "v" (.args [.var "x"])), (.fn "w" (.args [.var "x"]))]}

/-- The heads `rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- `rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction` over ℂ, off the branch cut, where `P/Q` is not constant. -/
def rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction : CalculusRule := {rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction with
  id := rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.conditions ++ (.ne (.var "p") (.int 0) :: predicateConditionsOnFunctions [Heads.nonconstantSymbol]
    [((.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))),
      (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.int (-1))))])
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.var "p")))]}

/-- The heads `rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.derivative,
    OSR.Heads.nonconstant]

/-- `rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction` over ℂ, off the branch cuts, where `P/Q` is not constant. -/
def rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionNonconstantFunction : CalculusRule := {rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction with
  id := rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.conditions ++ (.ne (.var "p") (.int 0) :: predicateConditionsOnFunctions [Heads.nonconstantSymbol]
    [((.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))),
      (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.int (-1))))])
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.var "p"))), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]}

/-- The heads `rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionNonconstantFunction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.derivative,
    OSR.Heads.nonconstant]

/-- `rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction` over ℂ, off the branch cut, where `P/Q` is not constant. -/
def rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction : CalculusRule := {rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction with
  id := rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.conditions ++ (.ne (.var "p") (.int 0) :: predicateConditionsOnFunctions [Heads.nonconstantSymbol]
    [((.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))),
      (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.int (-1))))])
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.var "p")))]}

/-- The heads `rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.derivative,
    OSR.Heads.nonconstant]

/-- `rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts` over ℂ, off the branch cut, where `P/Q` is not constant. -/
def rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsNonconstantFunction : CalculusRule := {rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts with
  id := rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.conditions ++ (.ne (.var "n") (.int 0) :: predicateConditionsOnFunctions [Heads.nonconstantSymbol]
    [((.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))),
      (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.int (-1))))])
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.var "n")))]}

/-- The heads `rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsNonconstantFunction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.derivative,
    OSR.Heads.nonconstant]

/-- `rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion` over ℝ, where `v` is positive. -/
def rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionPositiveArgument : CalculusRule := {rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion with
  id := rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion.id ++ "PositiveArgument"
  conditions := [.pred ⟨"osr1", "above"⟩ "x" (.args [(.fn "v" (.args [.var "x"])), .int 0]) (.args [])]}

/-- The heads `rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionPositiveArgument` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionPositiveArgument.heads : List HeadSemantics := [OSR.Heads.gamma, OSR.Heads.logGamma,
    Heads.differByPositiveReal]

/-- `rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts` over ℂ, off the branch cut, where `Px` is not constant. -/
def rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsNonconstantFunction : CalculusRule := {rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts with
  id := rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.id ++ "NonconstantFunction"
  conditions := [.ne (.var "n") (.int 0), .or (.ne (.var "Px1") (.int 0)) (.ne (.var "Px2") (.int 0))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.app2 .add (.var "Px0") (.app2 .mul (.var "Px1") (.var "x"))) (.app2 .mul (.var "Px2") (.pow (.var "x") (.int 2)))) (.var "n")))]}

/-- The heads `rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsNonconstantFunction.heads : List HeadSemantics := []

end

end OSR.Rubi
