module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.5: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting : CalculusRule where
  id := "integration.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m:3"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.var "q"))
  result := .app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))) (.var "I1")
  integrals := [("I1",.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.int (2)) (.int (-1)))) (.app2 .mul (.var "c") (.var "x"))) (.app2 .mul (.int (2)) (.var "p")))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.var "q")))]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "p"),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "p", "q"]
  priority := 1368
  description := "Normalize a weighted quadratic integrand using a discriminant or a relation between its affine factors."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m:4"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.var "q"))
  result := .app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))) (.var "I1")
  integrals := [("I1",.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.int (2)) (.int (-1)))) (.app2 .mul (.var "c") (.var "x"))) (.app2 .mul (.int (2)) (.var "p")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.var "q")))]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "p"),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0)]
  independent := ["a", "b", "c", "d", "f", "g", "h", "m", "p", "q"]
  priority := 1369
  description := "Normalize a weighted quadratic integrand using a discriminant or a relation between its affine factors."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReduction : CalculusRule where
  id := "integration.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m:32"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "h")) (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1))))) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1))))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .ne (.app2 .add (.pow (.var "e") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "d")) (.var "f"))) (.int (0)), .gt (.var "p") (.int (0)), .ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1))) (.int (0)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "h") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p", "q"]
  priority := 1389
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#32", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction : CalculusRule where
  id := "integration.rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m:34"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.var "b")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.int (-2))) (.var "g")) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "h")) (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.int (-2))) (.var "g")) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1))))) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.int (-1))) (.var "b")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.int (-2))) (.var "g")) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1))))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .gt (.var "p") (.int (0)), .ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1))) (.int (0)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "h") (.int 0)]
  independent := ["a", "b", "c", "d", "f", "g", "h", "p", "q"]
  priority := 1391
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus Filter Topology

def Section01_02_01_05.rubiSourceSection : String := "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q"

abbrev Section01_02_01_05.dPlusFTimesXSquared : Expr := Toolkit.sumExpression (Toolkit.variableExpression "d") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.squareExpression Toolkit.variableX))

/-- `Int[(g + h x) (a + c x^2)^p (d + f x^2)^q, x] :=
g Int[(a + c x^2)^p (d + f x^2)^q, x] + h Int[x (a + c x^2)^p (d + f x^2)^q, x]`. -/
def rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion : CalculusRule where
  id := "integration.rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.var "g") (.var "I1")) (.app2 .mul (.var "h") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["a", "c", "d", "f", "g", "h", "p", "q"]
  conditions := []
  priority := 280
  description := "Split the factor g + h x under the integral"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi s!"{Section01_02_01_05.rubiSourceSection}:13" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#13"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.var "q")))))]
  independent := ["a", "c", "e", "f", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 3500
  description := "RUBI 1.2.1.6 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:10" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#10"

def rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting : CalculusRule where
  id := "integration.rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "e")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 3510
  description := "RUBI 1.2.1.6 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:5" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#5"

def rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.var "p")))))]
  independent := ["a", "c", "d", "e", "f", "g", "h", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "e")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 3520
  description := "RUBI 1.2.1.6 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:6" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#6"

def rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.var "p")))))]
  independent := ["a", "b", "c", "d", "f", "g", "h", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 3530
  description := "RUBI 1.2.1.6 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:7" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#7"

def rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.var "p")))))]
  independent := ["a", "c", "d", "f", "g", "h", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 3540
  description := "RUBI 1.2.1.6 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:8" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#8"

def rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting : CalculusRule where
  id := "integration.rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.var "q")))))]
  independent := ["a", "b", "c", "e", "f", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "f"))) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 3550
  description := "RUBI 1.2.1.6 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:9" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.6 #26 -/
def rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion : CalculusRule where
  id := "integration.rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f"))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 11914
  description := "RUBI 1.2.1.6 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:26" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#26"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.6 #29 -/
def rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion : CalculusRule where
  id := "integration.rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "e")))) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "e"))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 11980
  description := "RUBI 1.2.1.6 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:29" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#29"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.6 #23 -/
def rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction : CalculusRule where
  id := "integration.rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "h")) (.var "e")) (.var "p")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "h")) (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.var "e")) (.var "p")) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "c", "d", "e", "f", "g", "h", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 12109
  description := "RUBI 1.2.1.6 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:23" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#23"

/-- RUBI 1.2.1.6 #24 -/
def rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06 : CalculusRule where
  id := "integration.rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.var "b")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.int (-2))) (.var "g")) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.int (-2))) (.var "g")) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.int (-1))) (.var "b")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.int (-2))) (.var "g")) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "f", "g", "h", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 12128
  description := "RUBI 1.2.1.6 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:24" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#24"

/-- RUBI 1.2.1.6 #17 -/
def rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction : CalculusRule where
  id := "integration.rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "c")) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")) (.var "e")) (.var "q"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.var "e")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.var "h")) (.var "f")) (.var "q"))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 3))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "c", "d", "e", "f", "g", "h", "p", "q"]
  conditions := [.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 12144
  description := "RUBI 1.2.1.6 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:17" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#17"

/-- RUBI 1.2.1.6 #22 -/
def rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06 : CalculusRule where
  id := "integration.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 12166
  description := "RUBI 1.2.1.6 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:22" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#22"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.6 #27 -/
def rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution : CalculusRule where
  id := "integration.rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-2)) (.var "e")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")))) (.pow (.var "x") (.int 4)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))) (.var "x")) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1))))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))]
  priority := 19019
  description := "RUBI 1.2.1.6 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:27" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#27"

/-- The heads of `rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution`. -/
noncomputable def rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution.heads : List HeadSemantics := []

/-- RUBI 1.2.1.6 #25 -/
def rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution : CalculusRule where
  id := "integration.rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-2)) (.var "g")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2)))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f"))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19082
  description := "RUBI 1.2.1.6 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:25" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#25"

/-- RUBI 1.2.1.6 #32 -/
def rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution : CalculusRule where
  id := "integration.rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "g")) (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "h")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "h")))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "h"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "c")))) (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "f", "g", "h"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "h") (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "h")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "g") (.int 2))) (.var "b")) (.var "f"))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "h"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "g"))) (.int 0)]
  priority := 19083
  description := "RUBI 1.2.1.6 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:32" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#32"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.6 #31 -/
def rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution : CalculusRule where
  id := "integration.rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "g")) (.var "h")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.var "g")) (.var "h")) (.var "c")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "c")) (.var "x"))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "g", "h"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "h") (.int 2))) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "g")) (.var "h")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "g") (.int 2))) (.var "c")) (.var "e"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.var "g"))) (.int 0)]
  priority := 19336
  description := "RUBI 1.2.1.6 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:31" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#31"

/-- RUBI 1.2.1.6 #30 -/
def rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution : CalculusRule where
  id := "integration.rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:30"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "g")) (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "h")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "h")))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "h"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "c")))) (.var "x"))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "h") (.int 2)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "h")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))))) (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "h"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "d")) (.var "h"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.var "g"))) (.int 0)]
  priority := 19404
  description := "RUBI 1.2.1.6 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:30" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#30"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.6 #28 -/
def rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution : CalculusRule where
  id := "integration.rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.var "g") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "e"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19657
  description := "RUBI 1.2.1.6 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:28" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#28"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.6 #1 -/
def rubi01_02_01_05Rule001LinearPowerTimesTwoQuadraticPowersRewriting : CalculusRule where
  id := "integration.rubi01_02_01_05Rule001LinearPowerTimesTwoQuadraticPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.var "q")))))]
  independent := ["g", "h", "m", "a", "b", "c", "p", "d", "e", "f", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.int 0)),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 202039
  description := "RUBI 1.2.1.6 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:1" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#1"

/-- RUBI 1.2.1.6 #11 -/
def rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "h")) (.app1 .arctan (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "h")) (.var "x")) (.pow (.var "g") (.int (-1))))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "h")) (.var "x")) (.pow (.var "g") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "f")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "h") (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 5) (.pow (.int 3) (.int (-1))))) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "f")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "h")) (.app1 .ln (.app2 .add (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "h")) (.var "x")) (.pow (.var "g") (.int (-1))))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "h")) (.var "x")) (.pow (.var "g") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))))) (.pow (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 5) (.pow (.int 3) (.int (-1))))) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "f")) (.int (-1)))))
  independent := ["g", "h", "a", "c", "d", "f"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.var "h") (.int 2)))) (.int 0),
    .gt (.var "a") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 202051
  description := "RUBI 1.2.1.6 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:11" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#11"

/-- RUBI 1.2.1.6 #14 -/
def rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated : CalculusRule where
  id := "integration.rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))))]
  independent := ["a", "b", "c", "p", "d", "e", "f", "q", "g", "h"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q")]
  priority := 202054
  description := "RUBI 1.2.1.6 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:14" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#14"

/-- RUBI 1.2.1.6 #15 -/
def rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated : CalculusRule where
  id := "integration.rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))))]
  independent := ["a", "c", "p", "d", "e", "f", "q", "g", "h"]
  conditions := [.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .int (.var "q"),
    .or (.gt (.var "p") (.int 0)) (.gt (.var "q") (.int 0))]
  priority := 202055
  description := "RUBI 1.2.1.6 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:15" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#15"

/-- RUBI 1.2.1.6 #16 -/
def rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction : CalculusRule where
  id := "integration.rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "h"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "c")))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.var "q")) (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "c")))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "q")) (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "c")))) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.var "q")) (.int 3)))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "c")))) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 3))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "p", "d", "e", "f", "q", "g", "h"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0)]
  priority := 202056
  description := "RUBI 1.2.1.6 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:16" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#16"

/-- RUBI 1.2.1.6 #18 -/
def rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction : CalculusRule where
  id := "integration.rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "h"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "c")))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "c")))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "q")) (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "h")))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "c")))) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 3))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "p", "d", "f", "q", "g", "h"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0)]
  priority := 202058
  description := "RUBI 1.2.1.6 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:18" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#18"

/-- RUBI 1.2.1.6 #19 -/
def rubi01_02_01_05Rule029TwoQuadraticPowersTimesLinearReduction : CalculusRule where
  id := "integration.rubi01_02_01_05Rule029TwoQuadraticPowersTimesLinearReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")))))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f")))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f"))))))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")))))) (.var "x")))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")))))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "c"))) (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")))))) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "g")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "a") (.var "h")) (.var "f"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.int (-1))) (.var "h")) (.var "c")) (.var "e"))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f")))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")))))))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f")))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")))))))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "g")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "a") (.var "h")) (.var "f"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.int (-1))) (.var "h")) (.var "c")) (.var "e")))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.var "q")) (.int 4))))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "g")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "a") (.var "h")) (.var "f"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "h")) (.var "c")) (.var "e")))))) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 5))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "p", "d", "e", "f", "q", "g", "h"]
  conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))))) (.int 0)]
  priority := 202059
  description := "RUBI 1.2.1.6 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:19" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#19"

/-- RUBI 1.2.1.6 #20 -/
def rubi01_02_01_05Rule030QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction : CalculusRule where
  id := "integration.rubi01_02_01_05Rule030QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.int 2)) (.var "a")) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.var "a")) (.var "f"))))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.int (-2))) (.var "a")) (.var "c")) (.var "e")))) (.var "x")))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "g")) (.var "c")) (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (-1))) (.var "a")) (.var "e")) (.var "c")) (.var "e")))) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.int (-1))) (.var "h")) (.var "c")) (.var "e")))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.int 2)) (.var "a")) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.var "a")) (.var "f")))))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.int 2)) (.var "a")) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.var "a")) (.var "f")))))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.int (-1))) (.var "h")) (.var "c")) (.var "e")))) (.int (-1))) (.var "c")) (.var "e")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.var "q")) (.int 4))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.int 2)) (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.int (-1))) (.var "h")) (.var "c")) (.var "e")))) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 5))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "c", "p", "d", "e", "f", "q", "g", "h"]
  conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2))) (.int 0)]
  priority := 202060
  description := "RUBI 1.2.1.6 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:20" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#20"

/-- RUBI 1.2.1.6 #21 -/
def rubi01_02_01_05Rule031QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction : CalculusRule where
  id := "integration.rubi01_02_01_05Rule031QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f")) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.int (-1))) (.var "b")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f")))) (.app2 .mul (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.var "a")) (.var "f"))))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")))))) (.var "x")))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f")) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "c"))) (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.int (-1))) (.var "b")) (.var "f")))) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "g")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "h")) (.var "f"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "g")) (.var "c")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 2)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.int (-1))) (.var "b")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f")))) (.app2 .mul (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.var "a")) (.var "f")))))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "g")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "h")) (.var "f"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "g")) (.var "c")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))))) (.var "b")) (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "g")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "h")) (.var "f"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "g")) (.var "c")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))))) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 5))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "p", "d", "f", "q", "g", "h"]
  conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f")) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2))) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202061
  description := "RUBI 1.2.1.6 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:21" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#21"

/-- RUBI 1.2.1.5 #41 -/
def rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion : CalculusRule where
  id := "integration.rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "d")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "e")) (.var "f"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "f") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "d")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "e")) (.var "f"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "f") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "b")) (.var "c")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "h")) (.var "c")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "b") (.int 2))) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "h")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "c")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "g") (.var "b")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")) (.var "f")))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.var "c")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "h")) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "c")) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "b")) (.var "e")) (.var "f"))) (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "c")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "g") (.var "b")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")) (.var "f")))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["g", "h", "a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "d")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "e")) (.var "f"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "f") (.int 2)))) (.int 0)]
  priority := 202065
  description := "RUBI 1.2.1.5 #41"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:41" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#41"

/-- RUBI 1.2.1.5 #42 -/
def rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "d")) (.var "f"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "f") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "d")) (.var "f"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "f") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "b") (.int 2))) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "h")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.var "g") (.var "b")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")) (.var "f")))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "h")) (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "c")) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.var "g") (.var "b")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")) (.var "f")))) (.var "x"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["g", "h", "a", "b", "c", "d", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "d")) (.var "f"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "f") (.int 2)))) (.int 0)]
  priority := 202066
  description := "RUBI 1.2.1.5 #42"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:42" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#42"

/-- RUBI 1.2.1.5 #51 -/
def rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion : CalculusRule where
  id := "integration.rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["g", "h", "a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)]
  priority := 202075
  description := "RUBI 1.2.1.5 #51"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:51" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#51"

/-- RUBI 1.2.1.5 #52 -/
def rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion : CalculusRule where
  id := "integration.rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:52"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "h") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "g")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1))))) (.var "I1")) (.app2 .mul (.app2 .add (.app2 .mul (.var "h") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.app2 .mul (.var "c") (.var "x"))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.var "x"))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["g", "h", "a", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.int 0)]
  priority := 202076
  description := "RUBI 1.2.1.5 #52"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:52" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#52"

/-- RUBI 1.2.1.5 #53 -/
def rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["g", "h", "a", "b", "c", "d", "f"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)]
  priority := 202077
  description := "RUBI 1.2.1.5 #53"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:53" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#53"

/-- RUBI 1.2.1.5 #54 -/
def rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion : CalculusRule where
  id := "integration.rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))))) (.int 2))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "h") (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))))) (.int 2)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))))) (.int 2)))))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "h") (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))))) (.int 2))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))))) (.int 2))))))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["g", "h", "a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))))) (.int 2)) (.int 0)]
  priority := 202078
  description := "RUBI 1.2.1.5 #54"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:54" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#54"

/-- RUBI 1.2.1.5 #55 -/
def rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion : CalculusRule where
  id := "integration.rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2)))) (.int 2))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2)))) (.int 2)))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "h") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2)))) (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "c")) (.var "e"))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2)))) (.int 2))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "h") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2)))) (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "c")) (.var "e"))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["g", "h", "a", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2)))) (.int 2)) (.int 0)]
  priority := 202079
  description := "RUBI 1.2.1.5 #55"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:55" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#55"

/-- RUBI 1.2.1.5 #56 -/
def rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f"))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f"))) (.int 2))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "b")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f"))) (.int 2)))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "h") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f"))) (.int 2)))) (.app2 .mul (.app2 .mul (.var "g") (.var "b")) (.var "f"))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "b")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f"))) (.int 2))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "h") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f"))) (.int 2))))) (.app2 .mul (.app2 .mul (.var "g") (.var "b")) (.var "f"))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["g", "h", "a", "b", "c", "d", "f"]
  conditions := [.ne (.app2 .root (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f"))) (.int 2)) (.int 0)]
  priority := 202080
  description := "RUBI 1.2.1.5 #56"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:56" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#56"

/-- RUBI 1.2.1.5 #57 -/
def rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting : CalculusRule where
  id := "integration.rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "e") (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))) (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "e") (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))) (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["g", "h", "a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 202081
  description := "RUBI 1.2.1.5 #57"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:57" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#57"

/-- RUBI 1.2.1.5 #58 -/
def rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2)) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2)) (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2)) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2)) (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["g", "h", "a", "b", "c", "d", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 202082
  description := "RUBI 1.2.1.5 #58"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:58" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#58"

/-- RUBI 1.2.1.5 #59 -/
def rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm : CalculusRule where
  id := "integration.rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:59"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "h")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-9)) (.var "c")) (.pow (.var "h") (.int 2))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "h"))) (.int 2)) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.app1 .arctan (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "h")) (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "h"))) (.int (-1))))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "h")) (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "h"))) (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))))) (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-9)) (.var "c")) (.pow (.var "h") (.int 2))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "h"))) (.int 2)) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "h")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-9)) (.var "c")) (.pow (.var "h") (.int 2))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "h"))) (.int 2)) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.app1 .ln (.app2 .add (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "h")) (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "h"))) (.int (-1))))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "h")) (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "h"))) (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))))
  independent := ["g", "h", "a", "b", "c", "d", "e", "f"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "a")) (.var "c"))))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.var "b") (.int 2))) (.pow (.var "h") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.var "c")) (.pow (.var "h") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.app2 .mul (.app2 .mul (.int (-9)) (.var "c")) (.pow (.var "h") (.int 2))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "h"))) (.int 2)) (.int (-1)))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 202083
  description := "RUBI 1.2.1.5 #59"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:59" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#59"

/-- RUBI 1.2.1.5 #60 -/
def rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting : CalculusRule where
  id := "integration.rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1)))) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1)))) (.var "a")) (.app2 .mul (.app2 .mul (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1))))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.int (-1)))))]
  independent := ["g", "h", "a", "b", "c", "d", "e", "f"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "a")) (.var "c"))))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.var "b") (.int 2))) (.pow (.var "h") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.var "c")) (.pow (.var "h") (.int 2)))) (.int 0),
    .ge (.int 0) (.app2 .add (.app2 .mul (.int 4) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int (-1))))),
    .ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 202084
  description := "RUBI 1.2.1.5 #60"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:60" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#60"

/-- RUBI 1.2.1.6 #33 -/
def rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated : CalculusRule where
  id := "integration.rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))))]
  independent := ["a", "b", "c", "p", "d", "e", "f", "q", "g", "h"]
  priority := 202085
  description := "RUBI 1.2.1.6 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:33" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#33"

/-- RUBI 1.2.1.6 #34 -/
def rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated : CalculusRule where
  id := "integration.rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))))]
  independent := ["a", "c", "p", "d", "e", "f", "q", "g", "h"]
  priority := 202086
  description := "RUBI 1.2.1.6 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:34" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#34"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.6 #35 -/
def rubi01_02_01_05Rule057LinearPowerTimesTwoPowersOfQuadraticInLinearSubstitution : CalculusRule where
  id := "integration.rubi01_02_01_05Rule057LinearPowerTimesTwoPowersOfQuadraticInLinearSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:35"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.app2 .mul (.var "c") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.app2 .mul (.var "f") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["g", "h", "u0", "u1", "m", "a", "b", "c", "p", "d", "e", "f", "q"]
  conditions := [.or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 1)),
    .ne (.var "u1") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 202087
  description := "RUBI 1.2.1.6 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:35" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#35"

/-- RUBI 1.2.1.6 #36 -/
def rubi01_02_01_05Rule058LinearPowerTimesPowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearSubstitution : CalculusRule where
  id := "integration.rubi01_02_01_05Rule058LinearPowerTimesPowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:36"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.app2 .mul (.var "f") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["g", "h", "u0", "u1", "m", "a", "c", "p", "d", "e", "f", "q"]
  conditions := [.or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 1)),
    .ne (.var "u1") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 202088
  description := "RUBI 1.2.1.6 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:36" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#36"

end

end OSR.Rubi
