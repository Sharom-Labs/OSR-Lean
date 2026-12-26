module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.LinearCombinationOfIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

def rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase : CalculusRule where
  id := "integration.rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:43"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul Toolkit.powerMOfLinearDE (Toolkit.exponentialOfNTimesArctanhOfCTimesExpression (Toolkit.linearExpression "a" "b"))
  result := .app2 .mul (Toolkit.exponentialOfNTimesArctanhOfCTimesExpression (.var "a")) (.var "I1")
  integrals := [("I1", Toolkit.powerMOfLinearDE)]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.eq (.var "b") (.int 0)]
  priority := 6804
  description := "RUBI 7.3.6 #43: remove a constant exponential"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#43"}]}

end

section
open OSR OSR.Calculus

/-- Rubi 7.3.6, release cell 41. -/
def rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:41"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.exponentialExpression (Toolkit.productExpression (.var "n") (Toolkit.hyperbolicArctangentExpression (Toolkit.productExpression (.var "c") (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x")))))))
  result := .var "I1"
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (.var "a") (.var "c"))) (Toolkit.productExpression (Toolkit.productExpression (.var "b") (.var "c")) (.var "x"))) (Toolkit.productExpression (.var "n") (Toolkit.powerExpression (.int (2)) (.int (-1))))) (Toolkit.powerExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "a")) (.var "c"))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "b")) (.var "c")) (.var "x"))) (Toolkit.productExpression (.var "n") (Toolkit.powerExpression (.int (2)) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "n"]
  conditions := []
  priority := 6802
  description := "Integrate under the printed RUBI conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#41", license := some "MIT"}]}

/-- The heads `rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting` uses. -/
noncomputable def rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting.heads : List HeadSemantics := []

/-- Rubi 7.3.6, release cell 43. -/
def rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:43"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (.var "x"))) (.var "m")) (Toolkit.exponentialExpression (Toolkit.productExpression (.var "n") (Toolkit.hyperbolicArctangentExpression (Toolkit.productExpression (.var "c") (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x"))))))))
  result := .var "I1"
  integrals := [("I1",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (.var "x"))) (.var "m")) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (.var "a") (.var "c"))) (Toolkit.productExpression (Toolkit.productExpression (.var "b") (.var "c")) (.var "x"))) (Toolkit.productExpression (.var "n") (Toolkit.powerExpression (.int (2)) (.int (-1)))))) (Toolkit.powerExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "a")) (.var "c"))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "b")) (.var "c")) (.var "x"))) (Toolkit.productExpression (.var "n") (Toolkit.powerExpression (.int (2)) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 6804
  description := "Integrate under the printed RUBI conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#43", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:44"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2))))) (.int (-1)))) (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int (2)) (.int (-1))))))) (.pow (.app2 .add (.app2 .add (.int (1)) (.var "a")) (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "e"))) (.int (0)), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int (2))) (.var "c")) (.app2 .mul (.var "e") (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2))))))) (.int (0)), .or (.int (.var "p")) (.gt (.app2 .mul (.var "c") (.pow (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2))))) (.int (-1)))) (.int (0))),
    .ne (.var "u") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "p", "u"]
  priority := 6805
  description := "Integrate under the printed RUBI conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#44", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:46"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "c") (.int (-1))))) (.int (-1))))))))]
  conditions := [.ne (.var "u") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "n", "u"]
  priority := 6807
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#46", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:47"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.pow (.int (-1)) (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1)))),
    .ne (.var "u") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  independent := ["a", "n", "u"]
  priority := 6808
  description := "Integrate under the printed RUBI conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#47", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

end OSR.Rubi
