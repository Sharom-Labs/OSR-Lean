module

public import OSR.FractionalPower.QuadraticToolkit
public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_02_01.Lemmas
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To082
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.SymDeriv
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "d") (.int 0)),
    .or (.int (.var "p")) (.eq (.app2 .add (.var "m") (.var "p")) (.int 0)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 18633
  description := "RUBI 1.2.1.3 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:21" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#21"

def rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 3400
  description := "RUBI 1.2.1.3 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:27" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#27"

/-- rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction with NeQ[Multiply[c, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked) -/
def rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.var "g")))))) (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 9008
  description := "rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction with NeQ[Multiply[c, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:15" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#15"

/-- rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction with NeQ[Multiply[2, a, c, Add[p, 1]], 0] (numerically checked) -/
def rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.var "g")))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "c", "d", "e", "f", "g", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9111
  description := "rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction with NeQ[Multiply[2, a, c, Add[p, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:16" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#16"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section01_02_01_03Version4_16.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction with NeQ[Multiply[c, Add[p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], 0] -/
def rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .gt (.int (-1)) (.var "p"), .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int 0)]
  priority := 9261
  description := "rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction with NeQ[Multiply[c, Add[p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], 0]"
  provenance := Section01_02_01_03Version4_16.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:26" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#26"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have heq := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at heq
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hc0 : env "c" ≠ 0 := by intro h; simp [h] at hA0
  have hp0 : env "p" + 1 ≠ 0 := by intro h; simp [h] at hA0
  have hB0 : 2 * env "c" * env "d" + -1 * env "b" * env "e" ≠ 0 := by
    intro h; apply hA0.2; linear_combination h
  have he0 : env "e" ≠ 0 := by
    intro h
    have hd : env "d" = 0 := by
      have : env "c" * env "d" ^ 2 = 0 := by rw [h] at heq; linear_combination heq
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hc0
      · exact pow_eq_zero_iff (by norm_num) |>.1 h1
    apply hB0; rw [h, hd]; ring
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, hk_m, hk_p, Toolkit.toInt_two] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq1 : (q : 𝕜) + 1 ≠ 0 := by rw [← h_p]; exact hp0
  have em1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  have gm := hc (.gt (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  have hq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by simpa using gp)
  have hk : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.body → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, hk_m, hk_p, em1, em1', ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk0] at h
    first | exact h (by omega) | exact h.2 (by omega) | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hQ := hBody w hw
    simp [Defined, eval, hk_m, hk_p, em1, em1', ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk1, hQ]
  · filter_upwards [hF] with w hw
    have hQ := hBody w hw
    simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_p, em1, em1', ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk0, hQ, hA0]
  · simp only [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hQ0 := hBody t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 1) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_p, em1, em1', ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.body = (env "d" + env "e" * t) ^ k * (env "f" + env "g" * t) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, eval, hk_m, hk_p, em1, em1', ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.result) =
        fun w => (env "g" * (env "c" * env "d" + -1 * env "b" * env "e") + env "c" * env "e" * env "f") * (env "d" + env "e" * w) ^ k * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * (env "c" * (env "p" + 1) * (2 * env "c" * env "d" + -1 * env "b" * env "e"))⁻¹ + (-1 * env "e" * (env "m" * (env "g" * (env "c" * env "d" + -1 * env "b" * env "e") + env "c" * env "e" * env "f") + env "e" * (env "p" + 1) * (2 * env "c" * env "f" + -1 * env "b" * env "g"))) * (env "c" * (env "p" + 1) * (2 * env "c" * env "d" + -1 * env "b" * env "e"))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_p, em1, em1', ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hQd : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1
      norm_num
    have hDp := HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hDd
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ (Or.inl hQ0)) hQd
    refine ((((hDp.const_mul _).mul hQp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hQe : (env "a" + env "b" * t + env "c" * t ^ 2) = (env "d" + env "e" * t) * (env "c" * env "e" * t + -1 * env "c" * env "d" + env "b" * env "e") * (env "e" ^ 2)⁻¹ := by
      field_simp
      first | linear_combination heq | linear_combination -heq | linear_combination (-1) * heq
    rw [show (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) by rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel],
      zpow_add_one₀ hQ0]
    generalize (env "d" + env "e" * t) ^ (k - 1) = Dk
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Qp
    rw [hQe]
    rw [h_m, h_p] at *
    generalize hBe : 2 * env "c" * env "d" + -1 * env "b" * env "e" = Bv at hB0 ⊢
    field_simp
    subst hBe
    push_cast
    ring

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.Holds .real := rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.Holds .complex := rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.conditions rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body
    rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have h0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hfac : ∀ w, env "a" + env "c" * w ^ 2 = (env "d" + env "e" * w) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w) := by
    intro w
    field_simp
    first
    | linear_combination w * hrel
    | linear_combination (-w) * hrel
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, Toolkit.intValue_real_two] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkp, Toolkit.intValue_real_two] at h
  have emp : intValue? (env "m" + env "p") = some (km + kp) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm,
        (intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body →
      (km < 0 → env "d" + env "e" * w ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkp, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "c" * w ^ 2 ≠ 0 → env "d" + env "e" * w ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * w ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : km + kp < 0 → env "d" + env "e" * w ≠ 0 := fun h => by
      by_cases hm : km < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, FieldInterpretation.real, hkkp, emp, Toolkit.intValue_real_neg_one]
    tauto
  · filter_upwards with w
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (km + kp) * (env "f" + env "g" * t) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkkp, emp, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body =
        (env "d" + env "e" * t) ^ km * (env "f" + env "g" * t) *
        (env "a" + env "c" * t ^ 2) ^ kp := by
      simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, eval, FieldInterpretation.real, hkkm, hkkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ 2 ≠ 0 → env "d" + env "e" * t ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * t ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t) ^ km * (env "d" + env "e" * t) ^ kp =
        (env "d" + env "e" * t) ^ (km + kp) := by
      apply Toolkit.zpow_mul_zpow_of
      by_cases hL0 : env "d" + env "e" * t = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow, ← hmerge]
    ring

theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.conditions rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body
    rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have h0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hfac : ∀ w, env "a" + env "c" * w ^ 2 = (env "d" + env "e" * w) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w) := by
    intro w
    field_simp
    first
    | linear_combination w * hrel
    | linear_combination (-w) * hrel
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, Toolkit.intValue_complex_two] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkp, Toolkit.intValue_complex_two] at h
  have emp : intValue? (env "m" + env "p") = some (km + kp) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm,
        (intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body →
      (km < 0 → env "d" + env "e" * w ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkp, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "c" * w ^ 2 ≠ 0 → env "d" + env "e" * w ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * w ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : km + kp < 0 → env "d" + env "e" * w ≠ 0 := fun h => by
      by_cases hm : km < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, FieldInterpretation.complex, hkkp, emp, Toolkit.intValue_complex_neg_one]
    tauto
  · filter_upwards with w
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (km + kp) * (env "f" + env "g" * t) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkkp, emp, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body =
        (env "d" + env "e" * t) ^ km * (env "f" + env "g" * t) *
        (env "a" + env "c" * t ^ 2) ^ kp := by
      simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, eval, FieldInterpretation.complex, hkkm, hkkp, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ 2 ≠ 0 → env "d" + env "e" * t ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * t ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t) ^ km * (env "d" + env "e" * t) ^ kp =
        (env "d" + env "e" * t) ^ (km + kp) := by
      apply Toolkit.zpow_mul_zpow_of
      by_cases hL0 : env "d" + env "e" * t = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow, ← hmerge]
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body
    rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "c" * (env "d") ^ 2) + (env "a" * (env "e") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
  have hn3_1 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_3 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have hb1 : k < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    have h' : ((k : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkk]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hb2 : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧ (k < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emmm1, emk1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn3_1 hn3_2 hn3_3 ⊢
    tauto
  · simp only [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m - 1) *
        ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emmm1, emk1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result) =
            fun w => (((((env "d" * env "g") + (env "e" * env "f")) *
            ((env "d" + (env "e" * w))) ^ (m)) * ((env "a" + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            ((((2 * env "c") * env "d") * (env "p" + 1)))⁻¹) +
            ((((-1) * env "e") *
            ((env "m" * ((env "d" * env "g") + (env "e" * env "f"))) +
            (((2 * env "e") * env "f") * (env "p" + 1)))) *
            ((((2 * env "c") * env "d") * (env "p" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        ((env "a" + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((env "d" * env "g") +
        (env "e" *
        env "f")))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((((2 * env "c") * env "d") * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3_3c : ((k : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb2 (by omega)
      · subst hm0
        exact absurd hb2 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb1 (by omega)
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 2))) ^ k =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        linear_combination (-2*env "a"*env "f"*Pk*Pm*((k : ℤ) : ℝ) - 2*env "a"*env "f"*Pk*Pm -
            2*env "c"*env "f"*Pk*Pm*t^2*((k : ℤ) : ℝ) - 2*env "c"*env "f"*Pk*Pm*t^2) * hr0

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body
    rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "c" * (env "d") ^ 2) + (env "a" * (env "e") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
  have hn3_1 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_3 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have hb1 : k < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkk, Complex.ext_iff] at h
    have h' : ((k : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hb2 : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧ (k < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emmm1, emk1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emk1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn3_1 hn3_2 hn3_3 ⊢
    tauto
  · simp only [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m - 1) *
        ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emmm1, emk1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result) =
            fun w => (((((env "d" * env "g") + (env "e" * env "f")) *
            ((env "d" + (env "e" * w))) ^ (m)) * ((env "a" + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            ((((2 * env "c") * env "d") * (env "p" + 1)))⁻¹) +
            ((((-1) * env "e") *
            ((env "m" * ((env "d" * env "g") + (env "e" * env "f"))) +
            (((2 * env "e") * env "f") * (env "p" + 1)))) *
            ((((2 * env "c") * env "d") * (env "p" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        ((env "a" + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((env "d" * env "g") +
        (env "e" *
        env "f")))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((((2 * env "c") * env "d") * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3_3c : ((k : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb2 (by omega)
      · subst hm0
        exact absurd hb2 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb1 (by omega)
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 2))) ^ k =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        linear_combination (-2*env "a"*env "f"*Pk*Pm*((k : ℤ) : ℂ) - 2*env "a"*env "f"*Pk*Pm -
            2*env "c"*env "f"*Pk*Pm*t^2*((k : ℤ) : ℂ) - 2*env "c"*env "f"*Pk*Pm*t^2) * hr0

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.3 #1 when c (m + 2 p + 2) ≠ 0 -/
def rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1))))
  independent := ["b", "c", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)]
  priority := 7110
  description := "RUBI 1.2.1.3 #1 when c (m + 2 p + 2) ≠ 0"
  provenance := Section01_02_01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:1" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #1** with `c (m + 2 p + 2) ≠ 0`. -/
theorem rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body
      rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have hcK : env "c" * (env "m" + 2 * env "p" + 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "b" * env "g" * (env "m" + env "p" + 1) +
      -1 * env "c" * env "f" * (env "m" + 2 * env "p" + 2) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body →
      (k < 0 → env "e" ≠ 0 ∧ w ≠ 0) ∧ (q < 0 → env "b" * w + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hDG : ∀ w, (k < 0 → env "e" ≠ 0 ∧ w ≠ 0) →
      (q < 0 → env "b" * w + env "c" * w ^ 2 ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
    intro w h1 h2
    simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two, hcK]
    exact ⟨h1, fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result =
        env "g" * ((env "e" * w) ^ k * (env "b" * w + env "c" * w ^ 2) ^ (q + 1)) *
          (env "c" * (env "m" + 2 * env "p" + 2))⁻¹ := by
      intro w
      simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, hkm, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two, mul_assoc]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body =
        (env "e" * t) ^ k * (env "f" + env "g" * t) * (env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result) =
        fun w => env "g" * ((env "e" * w) ^ k * (env "b" * w + env "c" * w ^ 2) ^ (q + 1)) *
          (env "c" * (env "m" + 2 * env "p" + 2))⁻¹ from funext hE]
    have hct : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hu : env "b" * t + env "c" * t ^ 2 ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "b" * t + env "c" * t ^ 2 ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have key : ((k : ℤ) : 𝕜) * (env "e" * t) ^ (k - 1) * (env "e" * 1) *
        (env "b" * t + env "c" * t ^ 2) = (k : 𝕜) * (env "e" * t) ^ k * (env "b" + env "c" * t) := by
      rcases em (k = 0) with h0 | h0
      · subst h0
        simp
      · have hx1 : env "e" * t ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases h : k < 0
          · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
          · exact Or.inr (by omega)
        rw [show (env "e" * t) ^ k = (env "e" * t) ^ (k - 1) * (env "e" * t) by
          rw [← Toolkit.zpow_add_one_of _ _ hx1, sub_add_cancel]]
        ring
    have hQ : HasDerivAt (fun w => env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      ((hasDerivAt_id' t).const_mul (env "b")).add (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow k _ hct)
      ((hasDerivAt_id' t).const_mul (env "e"))).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hu) hQ)).const_mul (env "g")).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "b" * t + env "c" * t ^ 2) ^ q = V at key ⊢
    generalize (env "e" * t) ^ (k - 1) = Pm at key ⊢
    generalize (env "e" * t) ^ k = C at key ⊢
    rw [hm, hp] at hcK heq ⊢
    push_cast at key ⊢
    rw [mul_inv_eq_iff_eq_mul₀ hcK]
    linear_combination (env "g" * V) * key + (C * V) * heq

theorem rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.3 #13 when 2 c^2 (p + 1) (2 p + 3) ≠ 0 -/
def rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 1))) (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 0)]
  priority := 7220
  description := "RUBI 1.2.1.3 #13 when 2 c^2 (p + 1) (2 p + 3) ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:13" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#13"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #13** with `2 c² (p + 1) (2 p + 3) ≠ 0`. -/
theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.body rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have hW : (2 * env "c" ^ 2 * (env "p" + 1) * (2 * env "p" + 3)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have h1 : env "b" ^ 2 * env "e" * env "g" * (env "p" + 2) + -1 * 2 * env "a" * env "c" * env "e" * env "g" +
      env "c" * (2 * env "c" * env "d" * env "f" + -1 * env "b" * (env "e" * env "f" + env "d" * env "g")) *
        (2 * env "p" + 3) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.body ↔ (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) := by
    intro w
    simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkp, Toolkit.toInt_two]
  have hDG : ∀ w, (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) → Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.result := by
    intro w h
    have hW' := hW
    simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq] at hW'
    simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨fun h' => h (by omega), ⟨⟨hW'.1.1.1, fun hc0 => hW'.1.1.2 (by rw [hc0]; ring)⟩,
      hW'.1.2⟩, hW'.2⟩
  have ht := (hD t).1 hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w ((hD w).1 hw)
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.result =
        -1 * ((env "b" * env "e" * env "g" * (env "p" + 2) + -1 * env "c" * (env "e" * env "f" + env "d" * env "g") * (2 * env "p" + 3)) + (-1 * 2 * env "c" * env "e" * env "g" * (env "p" + 1)) * w) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * (2 * env "c" ^ 2 * (env "p" + 1) * (2 * env "p" + 3))⁻¹ := by
      intro w
      simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, eval, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.body =
        (env "d" + env "e" * t) * (env "f" + env "g" * t) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, eval, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.result) =
        fun w => -1 * ((env "b" * env "e" * env "g" * (env "p" + 2) + -1 * env "c" * (env "e" * env "f" + env "d" * env "g") * (2 * env "p" + 3)) + (-1 * 2 * env "c" * env "e" * env "g" * (env "p" + 1)) * w) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * (2 * env "c" ^ 2 * (env "p" + 1) * (2 * env "p" + 3))⁻¹ from funext hE]
    have hu : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hu0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hQ : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine (((((hasDerivAt_id' t).const_mul (-1 * 2 * env "c" * env "e" * env "g" * (env "p" + 1))).const_add (env "b" * env "e" * env "g" * (env "p" + 2) + -1 * env "c" * (env "e" * env "f" + env "d" * env "g") * (2 * env "p" + 3))).const_mul (-1)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu) hQ)).mul_const _ |>.congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Y
    simp only [hp] at h1 hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    linear_combination (-(Y * ((q : 𝕜) + 1))) * h1

theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.3 #25 when c (m + 2 p + 2) ≠ 0 and e ≠ 0 -/
def rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1))))
  independent := ["a", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "f")) (.app2 .add (.var "p") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 7250
  description := "RUBI 1.2.1.3 #25 when c (m + 2 p + 2) ≠ 0 and e ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:25" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#25"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #25** with `c (m + 2 p + 2) ≠ 0` and `e ≠ 0`. -/
theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.body rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have hW : (env "c" * (env "m" + 2 * env "p" + 2)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have h2 : env "m" * (env "d" * env "g" + env "e" * env "f") + 2 * env "e" * env "f" * (env "p" + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "f")) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.body →
      (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hDG : ∀ w, (k < 0 → (env "d" + env "e" * w) ≠ 0) → (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
    intro w h1 h2
    have hW' := hW
    simp only [mul_ne_zero_iff] at hW'
    simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, Defined, eval, hkm, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨⟨h1, fun h => h2 (by omega)⟩, hW'.1, hW'.2⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.result =
        env "g" * (env "d" + env "e" * w) ^ k * (env "a" + env "c" * w ^ 2) ^ (q + 1) * (env "c" * (env "m" + 2 * env "p" + 2))⁻¹ := by
      intro w
      simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, eval, hkm, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.body =
        (env "d" + env "e" * t) ^ k * (env "f" + env "g" * t) * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.result) =
        fun w => env "g" * (env "d" + env "e" * w) ^ k * (env "a" + env "c" * w ^ 2) ^ (q + 1) * (env "c" * (env "m" + 2 * env "p" + 2))⁻¹ from funext hE]
    have hA : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hB : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hB0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have key : (k : 𝕜) * (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) = (k : 𝕜) * (env "d" + env "e" * t) ^ k := by
      rcases em (k = 0) with h0 | h0
      · subst h0; simp
      · have h' : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases h : k < 0
          · exact Or.inl (ht.1 h)
          · exact Or.inr (by omega)
        rw [show (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hQ : HasDerivAt (fun w => env "a" + env "c" * w ^ 2) (env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).pow 2).const_mul (env "c")).const_add (env "a")
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow k _ hA)
      (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d"))).const_mul (env "g")).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hB) hQ)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.zpow_add_one_of _ _ hB0]
    generalize (env "a" + env "c" * t ^ 2) ^ q = Y
    generalize (env "d" + env "e" * t) ^ (k - 1) = Z at key ⊢
    generalize (env "d" + env "e" * t) ^ k = X at key ⊢
    simp only [hm, hp] at h2 hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    refine mul_left_cancel₀ (pow_ne_zero 2 he) ?_
    linear_combination (env "g" * env "e" * Y * env "c" * (env "e" * t - env "d")) * key +
      (env "g" * (k : 𝕜) * env "e" * Y * Z) * h1 - (env "c" * env "e" * X * Y) * h2

theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology


/-- RUBI 1.2.1.3 #24 when c (m + 2 p + 2) ≠ 0 and e ≠ 0 -/
def rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))))) (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 7260
  description := "RUBI 1.2.1.3 #24 when c (m + 2 p + 2) ≠ 0 and e ≠ 0"
  provenance := Section01_02_01_03Version4_16.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:24" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#24"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #24** with `c (m + 2 p + 2) ≠ 0` and `e ≠ 0`. -/
theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have hW : (env "c" * (env "m" + 2 * env "p" + 2)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have h2 : env "m" * (env "g" * (env "c" * env "d" + -1 * env "b" * env "e") + env "c" * env "e" * env "f") +
      env "e" * (env "p" + 1) * (2 * env "c" * env "f" + -1 * env "b" * env "g") = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body →
      (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hDG : ∀ w, (k < 0 → (env "d" + env "e" * w) ≠ 0) → (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
    intro w h1 h2
    have hW' := hW
    simp only [mul_ne_zero_iff] at hW'
    simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨⟨h1, fun h => h2 (by omega)⟩, hW'.1, hW'.2⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result =
        env "g" * (env "d" + env "e" * w) ^ k * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * (env "c" * (env "m" + 2 * env "p" + 2))⁻¹ := by
      intro w
      simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, hkm, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body =
        (env "d" + env "e" * t) ^ k * (env "f" + env "g" * t) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result) =
        fun w => env "g" * (env "d" + env "e" * w) ^ k * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * (env "c" * (env "m" + 2 * env "p" + 2))⁻¹ from funext hE]
    have hA : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hB : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hB0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have key : (k : 𝕜) * (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) = (k : 𝕜) * (env "d" + env "e" * t) ^ k := by
      rcases em (k = 0) with h0 | h0
      · subst h0; simp
      · have h' : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases h : k < 0
          · exact Or.inl (ht.1 h)
          · exact Or.inr (by omega)
        rw [show (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hQ : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow k _ hA)
      (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d"))).const_mul (env "g")).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hB) hQ)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.zpow_add_one_of _ _ hB0]
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Y
    generalize (env "d" + env "e" * t) ^ (k - 1) = Z at key ⊢
    generalize (env "d" + env "e" * t) ^ k = X at key ⊢
    simp only [hm, hp] at h2 hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    refine mul_left_cancel₀ (pow_ne_zero 2 he) ?_
    linear_combination (env "g" * env "e" * Y * (env "c" * env "e" * t + env "b" * env "e" - env "c" * env "d")) * key +
      (env "g" * (k : 𝕜) * env "e" * Y * Z) * h1 - (env "e" * X * Y) * h2

theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.3 #20 when d ≠ 0 and e ≠ 0 -/
def rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 7402
  description := "RUBI 1.2.1.3 #20 when d ≠ 0 and e ≠ 0"
  provenance := Section01_02_01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:20" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#20"

/-- RUBI 1.2.1.3 #19 when e^p ≠ 0 -/
def rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))) (.var "p"))))]
  independent := ["b", "c", "e", "f", "g", "m", "p"]
  conditions := [.int (.var "p"),
    .ne (.pow (.var "e") (.var "p")) (.int 0)]
  priority := 7403
  description := "RUBI 1.2.1.3 #19 when e^p ≠ 0"
  provenance := Section01_02_01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:19" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#19"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #20** with `d ≠ 0` and `e ≠ 0`: `a + b x + c x² = (d + e x) (a/d + c x/e)`. -/
theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hdi : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hQ : ∀ w : 𝕜, (env "a" + env "b" * w + env "c" * w ^ 2) = (env "d" + env "e" * w) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w) := fun w => by
    linear_combination (-w * (env "d")⁻¹ * (env "e")⁻¹) * h1 +
      (env "c" * env "d" * (env "e")⁻¹ * w - env "b" * w * env "e" * (env "e")⁻¹) * hdi +
      (env "a" * env "e" * (env "d")⁻¹ * w - env "b" * w) * hei - env "a" * hdi - env "c" * w ^ 2 * hei
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "m" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body →
      (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkmp, hkp, Toolkit.toInt_neg_one, hd, he]
    refine ⟨fun hkq hD0 => ?_, fun hq hL => h2' hq (by rw [hQ w, hL, mul_zero])⟩
    by_cases hq : q < 0
    · exact h2' hq (by rw [hQ w, hD0, zero_mul])
    · exact h1' (by omega) hD0
  · exact Eventually.of_forall fun w => by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, eval, hkm, hkp, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hz : env "d" + env "e" * t ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hD0 : env "d" + env "e" * t = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.1 (by omega) hD0
        have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2 (by omega) (by rw [hQ t, hD0, zero_mul])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hD0
    rw [hQ t, mul_zpow, zpow_add' hz]
    ring

theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **1.2.1.3 #19** with `eᵖ ≠ 0`. -/
theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "m" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hep : env "e" ^ q ≠ 0 := by
    have h := hc (.ne (.pow (.var "e") (.var "p")) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, hkp] at h
    exact h.2
  have he0 : q ≠ 0 → env "e" ≠ 0 := fun hq he => hep (by rw [he, zero_zpow q hq])
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body →
      (k < 0 → env "e" * w ≠ 0) ∧ (q < 0 → env "b" * w + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    exact ⟨fun hk => mul_ne_zero (h.1 hk).1 (h.1 hk).2, h.2⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    simp [Defined, eval, hkmp, hkp]
    refine ⟨fun hkq => ?_, fun hq hb => h2 hq (by
      rw [show env "b" * w + env "c" * w ^ 2 = w * (env "b" + env "c" * w) by ring, hb, mul_zero])⟩
    by_cases hq : q < 0
    · have hw : w ≠ 0 := fun hw => h2 hq (by rw [hw]; ring)
      exact ⟨he0 (by omega), hw⟩
    · have := h1 (by omega)
      exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, hkp, Toolkit.toInt_neg_one]
      exact ⟨fun hq => he0 (by omega), hep⟩
  · simp only [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result) =
        fun w => 1 * (env "e" ^ q)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, eval, assignmentWithIntegralValues, hkp, Toolkit.toInt_neg_one]
    rw [hfun]
    refine (hΦ.const_mul _).congr_deriv ?_
    simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, eval, hkm, hkp, hkmp, Toolkit.toInt_two]
    have hzp : env "e" * t ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases het : env "e" * t = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.1 (by omega) het
        have hq : 0 ≤ q := by
          by_contra hq
          have hw : t ≠ 0 := fun hw => ht.2 (by omega) (by rw [hw]; ring)
          exact mul_ne_zero (he0 (by omega)) hw het
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl het
    rw [zpow_add' hzp, mul_zpow (env "e") t q,
      show env "b" * t + env "c" * t ^ 2 = t * (env "b" + env "c" * t) by ring, mul_zpow t _ q,
      inv_mul_eq_iff_eq_mul₀ hep]
    ring

theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #16** with `2 a c (p + 1) ≠ 0`: the classical reduction of `p < -1`. -/
theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW : 2 * env "a" * env "c" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.body →
      (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkp, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, hkp1, Toolkit.toInt_two]
    exact fun h' => h (by omega)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkp1, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hW' := hW
    simp only [ne_eq, mul_eq_zero, not_or] at hW'
    exact ⟨fun h' => h (by omega), hW'⟩
  · simp only [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hkp1, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.body =
        (env "d" + env "e" * t) * (env "f" + env "g" * t) * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, eval, hkp, Toolkit.toInt_two]
    set u := (2 * env "a" * env "c" * (env "p" + 1))⁻¹ with hu_def
    have hU : 2 * env "a" * env "c" * (env "p" + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.result) =
        fun w => (env "a" * (env "e" * env "f" + env "d" * env "g") + -1 * (env "c" * env "d" * env "f" + -1 * env "a" * env "e" * env "g") * w) * u * (env "a" + env "c" * w ^ 2) ^ (q + 1) +
          -1 * (env "a" * env "e" * env "g" + -1 * env "c" * env "d" * env "f" * (2 * env "p" + 3)) * u * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hkp1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try ring
    rw [hfun, hEF]
    have hA1 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hA0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => env "a" + env "c" * w ^ 2) (env "c" * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (env "c")).const_add (env "a")
      convert this using 1; push_cast; ring
    have hN : HasDerivAt (fun w => env "a" * (env "e" * env "f" + env "d" * env "g") + -1 * (env "c" * env "d" * env "f" + -1 * env "a" * env "e" * env "g") * w)
        (-1 * (env "c" * env "d" * env "f" + -1 * env "a" * env "e" * env "g")) t := by
      simpa using ((hasDerivAt_id' t).const_mul (-1 * (env "c" * env "d" * env "f" + -1 * env "a" * env "e" * env "g"))).const_add (env "a" * (env "e" * env "f" + env "d" * env "g"))
    refine (((hN.mul_const u).mul (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hin)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hA0]
    generalize (env "a" + env "c" * t ^ 2) ^ q = Y
    clear_value u
    simp only [hp] at hU ⊢
    push_cast
    linear_combination (Y * (env "d" + env "e" * t) * (env "f" + env "g" * t)) * hU

theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #15** with `c (p + 1) (b² - 4 a c) ≠ 0`: the classical reduction of `p < -1`. -/
theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "c" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.body →
      (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, Defined, eval, hkp, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, hkp1, Toolkit.toInt_two]
    exact fun h' => h (by omega)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkp1, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    refine ⟨fun h' => h (by omega), ?_⟩
    simpa using hW'
  · simp only [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hkp1, Toolkit.toInt_two]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.body =
        (env "d" + env "e" * t) * (env "f" + env "g" * t) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, eval, hkp, Toolkit.toInt_two]
    set u := (env "c" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹ with hu_def
    have hU : (env "c" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.result) =
        fun w => ((env "a"*env "b"*env "e"*env "g" - 2*env "a"*env "c"*env "d"*env "g" - 2*env "a"*env "c"*env "e"*env "f" + env "b"*env "c"*env "d"*env "f") + (-2*env "a"*env "c"*env "e"*env "g" + env "b"^2*env "e"*env "g" - env "b"*env "c"*env "d"*env "g" - env "b"*env "c"*env "e"*env "f" + 2*env "c"^2*env "d"*env "f") * w) * u * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) + ((-1) * (((((env "b" ^ 2 * env "e") * env "g") * (env "p" + 2)) + ((((((-1) * 2) * env "a") * env "c") * env "e") * env "g")) + ((env "c" * ((((2 * env "c") * env "d") * env "f") + (((-1) * env "b") * ((env "e" * env "f") + (env "d" * env "g"))))) * ((2 * env "p") + 3)))) * u * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hkp1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try ring
    rw [hfun, hEF]
    have hA1 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hA0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; done) | (norm_num; ring) | ring | (funext w; simp only [id]; ring) | (funext w; simp only [id])
    have hN : HasDerivAt (fun w => (env "a"*env "b"*env "e"*env "g" - 2*env "a"*env "c"*env "d"*env "g" - 2*env "a"*env "c"*env "e"*env "f" + env "b"*env "c"*env "d"*env "f") + (-2*env "a"*env "c"*env "e"*env "g" + env "b"^2*env "e"*env "g" - env "b"*env "c"*env "d"*env "g" - env "b"*env "c"*env "e"*env "f" + 2*env "c"^2*env "d"*env "f") * w) (-2*env "a"*env "c"*env "e"*env "g" + env "b"^2*env "e"*env "g" - env "b"*env "c"*env "d"*env "g" - env "b"*env "c"*env "e"*env "f" + 2*env "c"^2*env "d"*env "f") t := by
      have := ((hasDerivAt_id' t).const_mul (-2*env "a"*env "c"*env "e"*env "g" + env "b"^2*env "e"*env "g" - env "b"*env "c"*env "d"*env "g" - env "b"*env "c"*env "e"*env "f" + 2*env "c"^2*env "d"*env "f")).const_add (env "a"*env "b"*env "e"*env "g" - 2*env "a"*env "c"*env "d"*env "g" - 2*env "a"*env "c"*env "e"*env "f" + env "b"*env "c"*env "d"*env "f")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    refine (((hN.mul_const u).mul (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hin)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hA0]
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Y
    clear_value u
    simp only [hp] at hU ⊢
    push_cast
    linear_combination (Y * (env "d" + env "e" * t) * (env "f" + env "g" * t)) * hU

theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (d + e x) (f + g x)/(a + b x + c x^2), when c ≠ 0 -/
def rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.var "x")) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "g"))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9104
  description := "∫ (d + e x) (f + g x)/(a + b x + c x^2), when c ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:11" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#11"

/-- ∫ (d + e x) (f + g x)/(a + c x^2), when c ≠ 0 -/
def rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.var "x")) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))]
  independent := ["a", "c", "d", "e", "f", "g"]
  conditions := [.ne (.var "c") (.int 0)]
  priority := 9105
  description := "∫ (d + e x) (f + g x)/(a + c x^2), when c ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.body rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.result rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢
    first | exact hw | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0, hN1] at hw ⊢
    first | done | exact hw | tauto | (trace_state; sorry)
  · simp only [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.result) =
        fun w => ((((env "e" * env "g") * w) * (env "c")⁻¹) + ((1 * (env "c")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((((hasDerivAt_id' t).const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    first | (field_simp; ring) | (trace_state; sorry)

theorem rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.body rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.result rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢
    first | exact hw | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0] at hw ⊢
    first | done | exact hw | tauto | (trace_state; sorry)
  · simp only [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.result) =
        fun w => ((((env "e" * env "g") * w) * (env "c")⁻¹) + ((1 * (env "c")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((((hasDerivAt_id' t).const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    first | (field_simp; ring) | (trace_state; sorry)

theorem rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.Holds .real := rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.Holds .complex := rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.Holds .real := rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.Holds .complex := rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.3 #2: splitting into two integrals. -/
theorem rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.conditions
      rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.body rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.result
      rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 2) p = W1 at *
  generalize P.pow t (m + 1) = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  field_simp

theorem rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real : rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex : rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #3: rewriting as the same integral. -/
theorem rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated.conditions
      rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated.body rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated.result
      rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #4: rewriting as the same integral. -/
theorem rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.body rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #9: rewriting as the same integral. -/
theorem rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated.conditions
      rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated.body rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated.result
      rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #10: rewriting as the same integral. -/
theorem rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.body rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.3 #30: raising `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule030LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule030LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule030LinearPowerTimesLinearTimesQuadraticPowerReduction.body
        rubi01_02_01_03Version4_16Rule030LinearPowerTimesLinearTimesQuadraticPowerReduction.result
      rubi01_02_01_03Version4_16Rule030LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule030LinearPowerTimesLinearTimesQuadraticPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hk2, hn2, hk3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + p + 1 = w2 at *
  generalize hw3 : 2 * c * d + -(b * e) = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  have hk : m * (d * g + -(e * f)) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2) = 0 := by
    simpa only [mul_eq_zero] using hk1
  push_cast
  linear_combination W2 * W4 * hk

theorem rubi01_02_01_03Version4_16Rule030LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule030LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real
  :=
  rubi01_02_01_03Version4_16Rule030LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule030LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule030LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents
  .complex :=
  rubi01_02_01_03Version4_16Rule030LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #13: two linear factors times a power of a quadratic, closed form. -/
theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.body rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, ⟨hc, hp⟩, hp3⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := ((hasDerivAt_pow_add_one K (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t)).mul (hasDerivAt_line
      (-(b * e * g * (p + 2) + -(c * (e * f + d * g) * (2 * p + 3)))) (2 * c * e * g * (p + 1))
      t)).const_mul (2 * c ^ 2 * (p + 1) * (2 * p + 3))⁻¹
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c ^ 2 * (p + 1) * (2 * p + 3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp) hp3)
  generalize (2 * c ^ 2 * (p + 1) * (2 * p + 3))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0 + k0 * (p + 1) * W * h0

theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #18: the residual version of #14. -/
theorem rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.body rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.result
      rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, hc1, hp3⟩ := hcs
  have hc : c ^ 2 ≠ 0 := pow_ne_zero 2 hc1
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t)).mul (hasDerivAt_line ((e * f + d * g) * (2 * p + 3))
      (2 * e * g * (p + 1)) t)).const_mul (2 * c * (p + 1) * (2 * p + 3))⁻¹).add
    (hΦ.const_mul (-((a * e * g + -(c * d * f * (2 * p + 3))) * (c * (2 * p + 3))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c * (p + 1) * (2 * p + 3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc1) hp) hp3)
  generalize (2 * c * (p + 1) * (2 * p + 3))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := c * (2 * p + 3))
    (mul_ne_zero hc1 hp3)
  generalize (c * (2 * p + 3))⁻¹ = k1 at hk1 ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  have hk : k1 = 2 * (p + 1) * k0 := by
    linear_combination (2 * (p + 1) * k0) * hk1 - k1 * hk0
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0 +
    (a * e * g + -(c * d * f * (2 * p + 3))) * W * hk

theorem rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

set_option maxHeartbeats 400000 in
theorem rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.body
    rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.result rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.integrals
  intro env hc t hF
  have hn1_1 : env "c" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction])
  have hn1_2 : env "p" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.var "p") (.int 1)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction])
  have hn1_3 : (2 * env "p") + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction])
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.body →
      (m < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn1_1 hn1_2 hn1_3 ⊢
    tauto
  · simp only [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" + (env "c" * (t) ^ 2))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.result) =
            fun w => ((((((env "e" * env "f") + (env "d" * env "g")) * ((2 * env "p") + 3)) +
            ((((2 * env "e") * env "g") * (env "p" + 1)) * w)) *
            ((env "a" + (env "c" * (w) ^ 2))) ^ (m + 1)) *
            ((((2 * env "c") * (env "p" + 1)) * ((2 * env "p") + 3)))⁻¹) +
            (((-1) *
            (((env "a" * env "e") * env "g") +
            (((((-1) * env "c") * env "d") * env "f") * ((2 * env "p") + 3)))) *
            ((env "c" * ((2 * env "p") + 3)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.body =
        ((env "d" + (env "e" * t)) * (env "f" + (env "g" * t))) *
        ((env "a" + (env "c" * (t) ^ 2))) ^ (m) := by
      simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((((env "e" * env "f") + (env "d" * env "g")) *
        ((2 * env "p") + 3)))).add ((hasDerivAt_const t ((((2 * env "e") * env "g") *
        (env "p" + 1)))).mul (hasDerivAt_id' t))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((((2 * env "c") * (env "p" + 1)) * ((2 * env "p") + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn1_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_2
    have hn1_3c : (2 * ((m : ℤ) : ℝ)) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      field_simp
      ring
    · have hdmm : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "a" + (env "c" * (t) ^ 2))) ^ m =
          ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) =
          ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 2) =
          ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m]
      generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
      field_simp
      ring

set_option maxHeartbeats 400000 in
theorem rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.body
    rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.result rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.integrals
  intro env hc t hF
  have hn1_1 : env "c" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction])
  have hn1_2 : env "p" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.var "p") (.int 1)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction])
  have hn1_3 : (2 * env "p") + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction])
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.body →
      (m < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn1_1 hn1_2 hn1_3 ⊢
    tauto
  · simp only [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" + (env "c" * (t) ^ 2))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.result) =
            fun w => ((((((env "e" * env "f") + (env "d" * env "g")) * ((2 * env "p") + 3)) +
            ((((2 * env "e") * env "g") * (env "p" + 1)) * w)) *
            ((env "a" + (env "c" * (w) ^ 2))) ^ (m + 1)) *
            ((((2 * env "c") * (env "p" + 1)) * ((2 * env "p") + 3)))⁻¹) +
            (((-1) *
            (((env "a" * env "e") * env "g") +
            (((((-1) * env "c") * env "d") * env "f") * ((2 * env "p") + 3)))) *
            ((env "c" * ((2 * env "p") + 3)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction.body =
        ((env "d" + (env "e" * t)) * (env "f" + (env "g" * t))) *
        ((env "a" + (env "c" * (t) ^ 2))) ^ (m) := by
      simp [rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((((env "e" * env "f") + (env "d" * env "g")) *
        ((2 * env "p") + 3)))).add ((hasDerivAt_const t ((((2 * env "e") * env "g") *
        (env "p" + 1)))).mul (hasDerivAt_id' t))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((((2 * env "c") * (env "p" + 1)) * ((2 * env "p") + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn1_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_2
    have hn1_3c : (2 * ((m : ℤ) : ℂ)) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      field_simp
      ring
    · have hdmm : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "a" + (env "c" * (t) ^ 2))) ^ m =
          ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) =
          ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 2) =
          ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m]
      generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
      field_simp
      ring

/-- #17: the residual version of #13. -/
theorem rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.body rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.result
      rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, hc1, hp3⟩ := hcs
  have hc : c ^ 2 ≠ 0 := pow_ne_zero 2 hc1
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pow_add_one K (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t)).mul (hasDerivAt_line
      (-(b * e * g * (p + 2) + -(c * (e * f + d * g) * (2 * p + 3)))) (2 * c * e * g * (p + 1))
      t)).const_mul (2 * c ^ 2 * (p + 1) * (2 * p + 3))⁻¹).add
    (hΦ.const_mul ((b ^ 2 * e * g * (p + 2) + -(2 * a * c * e * g) + c *
      (2 * c * d * f + -(b * (e * f + d * g))) * (2 * p + 3)) * (2 * c ^ 2 * (2 * p + 3))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c ^ 2 * (p + 1) * (2 * p + 3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp) hp3)
  generalize (2 * c ^ 2 * (p + 1) * (2 * p + 3))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := 2 * c ^ 2 * (2 * p + 3))
    (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp3)
  generalize (2 * c ^ 2 * (2 * p + 3))⁻¹ = k1 at hk1 ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  have hk : k1 = (p + 1) * k0 := by linear_combination ((p + 1) * k0) * hk1 - k1 * hk0
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0 -
    (b ^ 2 * e * g * (p + 2) + -(2 * a * c * e * g) + c * (2 * c * d * f + -(b * (e * f + d * g)))
    * (2 * p + 3)) * W * hk

theorem rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

set_option maxHeartbeats 400000 in
theorem rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.conditions rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.body
    rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.result rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.integrals
  intro env hc t hF
  have hn2_1 : env "c" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction])
  have hn2_2 : env "p" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.var "p") (.int 1)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction])
  have hn2_3 : (2 * env "p") + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction])
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.body →
      (m < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn2_1 hn2_2 hn2_3 ⊢
    tauto
  · simp only [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m)) t :=
        by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.result) =
            fun w => ((((-1) *
            (((((env "b" * env "e") * env "g") * (env "p" + 2)) +
            ((((-1) * env "c") * ((env "e" * env "f") + (env "d" * env "g"))) *
            ((2 * env "p") + 3))) +
            ((((((-2) * env "c") * env "e") * env "g") * (env "p" + 1)) * w))) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (m + 1)) *
            ((((2 * (env "c") ^ 2) * (env "p" + 1)) * ((2 * env "p") + 3)))⁻¹) +
            (((((((env "b") ^ 2 * env "e") * env "g") * (env "p" + 2)) +
            (((((-2) * env "a") * env "c") * env "e") * env "g")) +
            ((env "c" *
            ((((2 * env "c") * env "d") * env "f") +
            (((-1) * env "b") * ((env "e" * env "f") + (env "d" * env "g"))))) *
            ((2 * env "p") + 3))) * (((2 * (env "c") ^ 2) * ((2 * env "p") + 3)))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.body =
        ((env "d" + (env "e" * t)) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m) := by
      simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul ((hasDerivAt_const t (((((env "b" * env "e") *
        env "g") * (env "p" + 2)) +
        ((((-1) * env "c") * ((env "e" * env "f") + (env "d" * env "g"))) *
        ((2 * env "p") + 3))))).add ((hasDerivAt_const t ((((((-2) * env "c") * env "e") *
        env "g") *
        (env "p" + 1)))).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((((2 * (env "c") ^ 2) * (env "p" + 1)) * ((2 * env "p") + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    have hn2_3c : (2 * ((m : ℤ) : ℝ)) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      field_simp
      ring
    · have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m]
      generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
      have hdn0 : ((m : ℤ) : ℝ) * 2 + 3 ≠ 0 := fun h0 => hn2_3c (by linear_combination (1) * h0)
      field_simp
      ring

set_option maxHeartbeats 400000 in
theorem rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.conditions rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.body
    rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.result rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.integrals
  intro env hc t hF
  have hn2_1 : env "c" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction])
  have hn2_2 : env "p" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.var "p") (.int 1)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction])
  have hn2_3 : (2 * env "p") + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction])
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.body →
      (m < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn2_1 hn2_2 hn2_3 ⊢
    tauto
  · simp only [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m)) t :=
        by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.result) =
            fun w => ((((-1) *
            (((((env "b" * env "e") * env "g") * (env "p" + 2)) +
            ((((-1) * env "c") * ((env "e" * env "f") + (env "d" * env "g"))) *
            ((2 * env "p") + 3))) +
            ((((((-2) * env "c") * env "e") * env "g") * (env "p" + 1)) * w))) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (m + 1)) *
            ((((2 * (env "c") ^ 2) * (env "p" + 1)) * ((2 * env "p") + 3)))⁻¹) +
            (((((((env "b") ^ 2 * env "e") * env "g") * (env "p" + 2)) +
            (((((-2) * env "a") * env "c") * env "e") * env "g")) +
            ((env "c" *
            ((((2 * env "c") * env "d") * env "f") +
            (((-1) * env "b") * ((env "e" * env "f") + (env "d" * env "g"))))) *
            ((2 * env "p") + 3))) * (((2 * (env "c") ^ 2) * ((2 * env "p") + 3)))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.body =
        ((env "d" + (env "e" * t)) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m) := by
      simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul ((hasDerivAt_const t (((((env "b" * env "e") *
        env "g") * (env "p" + 2)) +
        ((((-1) * env "c") * ((env "e" * env "f") + (env "d" * env "g"))) *
        ((2 * env "p") + 3))))).add ((hasDerivAt_const t ((((((-2) * env "c") * env "e") *
        env "g") *
        (env "p" + 1)))).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((((2 * (env "c") ^ 2) * (env "p" + 1)) * ((2 * env "p") + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    have hn2_3c : (2 * ((m : ℤ) : ℂ)) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      field_simp
      ring
    · have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m]
      generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
      have hdn0 : ((m : ℤ) : ℂ) * 2 + 3 ≠ 0 := fun h0 => hn2_3c (by linear_combination (1) * h0)
      field_simp
      ring

/-- #16: raising the exponent of a binomial quadratic. -/
theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨ha, hc⟩, hp⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t)).mul (hasDerivAt_line (a * (e * f + d * g))
      (-(c * d * f + -(a * e * g))) t)).const_mul (2 * a * c * (p + 1))⁻¹).add
    (hΦ.const_mul (-((a * e * g + -(c * d * f * (2 * p + 3))) * (2 * a * c * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp)
  generalize (2 * a * c * (p + 1))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0

theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #15: raising the exponent of the quadratic. -/
theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, ⟨hc, hp⟩, hd⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pow_add_one K (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t)).mul (hasDerivAt_line
      (-(2 * a * c * (e * f + d * g) + -(b * (c * d * f + a * e * g))))
      (b ^ 2 * e * g + -(b * c * (e * f + d * g)) + 2 * c * (c * d * f + -(a * e * g)))
      t)).const_mul (c * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹).add
    (hΦ.const_mul (-((b ^ 2 * e * g * (p + 2) + -(2 * a * c * e * g) + c *
      (2 * c * d * f + -(b * (e * f + d * g))) * (2 * p + 3)) *
      (c * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero hc hp) hd)
  generalize (c * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0

theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #24: the closed form when `e` times the linear factor divides the quadratic. -/
theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hm, ⟨hc, hn⟩, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := ((K.hasDerivAt_affine_pow_div hD0).mul (hasDerivAt_pow_add_one K (f := fun v => a + b * v + c * v ^ 2)
    hQ0
    (hasDerivAt_trinomial a b c t))).const_mul (g * (c * (m + 2 * p + 2))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 2))
    (mul_ne_zero hc hn)
  generalize (c * (m + 2 * p + 2))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + b * t + c * t ^ 2) * Di) = c * e * t + b * e + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + b * e + -(c * d)) * hDi
  apply mul_left_cancel₀ he
  linear_combination (-(e * (f + g * t) * U * W)) * hk0 - k0 * g * m * U * W * hX + k0 * U * W * hm

theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #25: the case `b = 0` of #24. -/
theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.body rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hm, ⟨hc, hn⟩, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := ((K.hasDerivAt_affine_pow_div hD0).mul (hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t))).const_mul (g * (c * (m + 2 * p + 2))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 2))
    (mul_ne_zero hc hn)
  generalize (c * (m + 2 * p + 2))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + c * t ^ 2) * Di) = c * e * t + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + -(c * d)) * hDi
  apply mul_left_cancel₀ he
  linear_combination (-(e * (f + g * t) * U * W)) * hk0 - k0 * g * m * U * W * hX + c * k0 * U * W
    * hm

theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #26: raising the exponent of the quadratic and lowering that of the linear factor. -/
theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, -, ⟨hc, hp⟩, hL⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_affine_pow_div hD0).mul (hasDerivAt_pow_add_one K
    (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t))).const_mul ((g * (c * d + -(b * e)) + c * e * f) *
      (c * (p + 1) * (2 * c * d + -(b * e)))⁻¹)).add
    (hΦ.const_mul (-(e * (m * (g * (c * d + -(b * e)) + c * e * f) + e * (p + 1) *
      (2 * c * f + -(b * g))) * (c * (p + 1) * (2 * c * d + -(b * e)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1) * (2 * c * d + -(b * e)))
    (mul_ne_zero (mul_ne_zero hc hp) hL)
  generalize (c * (p + 1) * (2 * c * d + -(b * e)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + b * t + c * t ^ 2) * Di) = c * e * t + b * e + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + b * e + -(c * d)) * hDi
  linear_combination (-((f + g * t) * U * W)) * hk0 +
    k0 * (p + 1) * (2 * c * f + -(b * g)) * U * W * hX

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #27: the case `b = 0` of #26. -/
theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, -, ⟨hc, hd⟩, hp⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_affine_pow_div hD0).mul (hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t))).const_mul ((d * g + e * f) * (2 * c * d * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(e * (m * (d * g + e * f) + 2 * e * f * (p + 1)) * (2 * c * d * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c * d * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hd) hp)
  generalize (2 * c * d * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + c * t ^ 2) * Di) = c * e * t + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + -(c * d)) * hDi
  linear_combination (-((f + g * t) * U * W)) * hk0 + 2 * k0 * (p + 1) * f * U * W * hX

theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #1: the closed form with a monomial factor. -/
theorem rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, hc, hn⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have hq : HasDerivAt (fun v => b * v + c * v ^ 2) (b + 2 * c * t) t := by
    simpa using hasDerivAt_trinomial 0 b c t
  have h := ((K.hasDerivAt_const_mul_pow_div hD0).mul (hasDerivAt_pow_add_one K hQ0 hq)).const_mul
    (g * (c * (m + 2 * p + 2))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk := mul_inv_cancel₀ (mul_ne_zero hc hn)
  generalize (c * (m + 2 * p + 2))⁻¹ = k at hk ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (e * t) m = U, P.pow (b * t + c * t ^ 2) p = W
  generalize (e * t)⁻¹ = Di at hDi ⊢
  linear_combination (-((f + g * t) * U * W)) * hk - k * U * W * h0 -
    g * k * m * U * W * (b + c * t) * hDi

theorem rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #20: the quadratic factors as `(d + e x) (a / d + c x / e)`. -/
theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result
      rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hp, hd, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, rfl⟩ := exists_eq_intCast_of_toInt? hp
  have hfac : ∀ x : 𝕜, a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    intro x
    field_simp
    linear_combination (-x) * h0
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * x) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  have hDp := hD.mono fun x hx => K.defined_add_int n hx
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  linear_combination (-(f + g * t)) * pow_add_mul_pow_eq_pow_mul_mul_pow K ⟨n, rfl⟩ (K.ne_zero _ _ hD.self_of_nhds) (hfac t)
    (m := m)

theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #21: the case `b = 0` of #20, also at a non-integer exponent. -/
theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
  (S : SplitsPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result
      rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, h2, -, hd, he⟩ := hcs
  have key : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + p) ∧
      P.powDefined (a * d⁻¹ + c * e⁻¹ * x) p ∧
      P.pow (d + e * x) (m + p) * P.pow (a * d⁻¹ + c * e⁻¹ * x) p =
        P.pow (d + e * x) m * P.pow (a + c * x ^ 2) p := by
    refine (hF.1.and hF.2).mono fun x ⟨hD, hQ⟩ => ?_
    by_cases hp : ∃ n, I.toInt? p = some n
    · obtain ⟨n, rfl⟩ := exists_eq_intCast_of_toInt? hp
      have hfac := add_mul_sq_eq_mul_linear_factors h0 hd he x
      exact ⟨K.defined_add_int n hD,
        K.int_defined _ n (right_ne_zero_of_mul (hfac ▸ K.ne_zero _ _ hQ)),
        pow_add_mul_pow_eq_pow_mul_mul_pow K ⟨n, rfl⟩ (K.ne_zero _ _ hD) hfac⟩
    · exact S a c d e m p x h0 (h1.resolve_left hp) (h2.resolve_left hp) he
        (fun ⟨n, hn⟩ => hp ⟨n, (I.toInt?_eq _ _).2 hn⟩) hD hQ
  refine ⟨⟨key.mono fun x h => h.1, by tauto, key.mono fun x h => h.2.1⟩, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  linear_combination (-(f + g * t)) * key.self_of_nhds.2.2

theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real splitsPower_real

theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex splitsPower_complex

omit [CharZero 𝕜] in
/-- #19: the quadratic factors as `(e x) (b + c x) / e`. -/
theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result
      rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, hep, hep0⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, rfl⟩ := exists_eq_intCast_of_toInt? hp
  have hfac : ∀ x : 𝕜, b * x + c * x ^ 2 = x * (b + c * x) := fun x => by ring
  have hDp := hD.mono fun x hx => K.defined_add_int n hx
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (b + c * x) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  refine ⟨⟨hDp, hY⟩, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  convert hΦ.const_mul (P.pow e n)⁻¹ using 1
  rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), hfac t]
  simp only [K.pow_int] at hep0 ⊢
  rw [mul_zpow, mul_zpow]
  field_simp

theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReduction, rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReduction, rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReduction, rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression]) (by simp)
    rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReduction, rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression]) (by simp)
    rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm, rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm, rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm_holds_real : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm, rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm, rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction, rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction, rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction, rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction, rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.complex] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.complex] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting.body rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting.result rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, -, ⟨k1, rfl⟩, -, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H3)
      (by ring) (rfl)
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ^ k1 = (d + e * x) ^ k1 * (b
      * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ := by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c
        * e * x) * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, ← zpow_mul e,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1]
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p * ((d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1
      * ((e ^ k1) ^ 2)⁻¹)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : d * (b * e - c * d) / e ^ 2 * e + c * d * x ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * e + c * d * x = (d * (b * e - c * d + c * e
        * x)) / (e) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (H2) (hn2)) (H3)
  have hz2 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 * e + c * d
      * x) (e := (k1 : 𝕜)) (r := d ^ k1 * (b * e - c * d + c * e * x) ^ k1 * (e ^ k1)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * e + c * d * x = d * (b * e - c * d + c * e * x)
          * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow, ← zpow_mul e,
          show (-1 : ℤ) * k1 = -k1 by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp4.1, hp5.1,
      mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H2)) ((zpow_ne_zero k1 hn2))) (inv_ne_zero ((zpow_ne_zero k1 H3)))⟩, ⟨hp2.1, hp3.1⟩, ?_⟩
  have hx1 : (b * e - c * d + c * e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx2 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  generalize (b * e - c * d + c * e * x) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Version4_16Rule028LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule028LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions rubi01_02_01_03Version4_16Rule028LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Version4_16Rule028LinearPowerTimesLinearTimesQuadraticPowerReduction.result
        rubi01_02_01_03Version4_16Rule028LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Version4_16Rule028LinearPowerTimesLinearTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule028LinearPowerTimesLinearTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H1 (by
    rw [show b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c = (b * e - 2 * c * d) * ((b
        * e - 2 * c * d) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hn3 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn4 : c * (p + 1) * (2 * c * d + -1 * b * e) ≠ 0 := by
    rw [show c * (p + 1) * (2 * c * d + -1 * b * e) = (-1) * (b * e - 2 * c * d) * c
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H7)) (hn3)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H9, hp1.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn6 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : 2 * c * d + -1 * b * e = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_03Version4_16Rule028LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule028LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Version4_16Rule028LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule028LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule028LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex :=
    rubi01_02_01_03Version4_16Rule028LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting.conditions rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting.body rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting.result rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq, -, -, -, rfl, -, hd, he, ha, hc0⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.pow.ne_zero _ _ h2
  have e1 : (d + e * x) * (a * e + c * d * x) = d * e * (a + c
      * x ^ 2) := by linear_combination x * hq
  have h5 : a * e + c * d * x ≠ 0 :=
    right_ne_zero_of_mul (e1 ▸ mul_ne_zero (mul_ne_zero hd he) h4)
  have hm : (-1 : 𝕜) = ((-1 : ℤ) : 𝕜) := by push_cast; rfl
  have p1 := L.pow_eq_of_zpow_eq (-1) h3 hm rfl
  have p2 := L.pow_eq_of_zpow_eq (-1) h5 hm rfl
  have p3 := L.pow_eq_of_zpow_eq (-1) hd hm rfl
  have p4 := L.pow_eq_of_zpow_eq (-1) he hm rfl
  have p5 := L.shift (e := -1 + p) 1 (-1) h2 rfl (by push_cast; ring) rfl
  refine ⟨⟨p5.1, p2.1, L.pow_ne p2.1⟩, ⟨p3.1, p4.1⟩, ?_⟩
  rw [p1.2, p2.2, p3.2, p4.2, p5.2, zpow_one]
  simp only [zpow_neg_one, inv_inv]
  generalize P.pow (a + c * x ^ 2) p = X at *
  generalize eA : d + e * x = A at *
  generalize eB : a + c * x ^ 2 = B at *
  field_simp
  linear_combination X * x * e1

theorem rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting_holds_real : rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting.HoldsForAllExponents .real := rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting_holds_complex : rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting.HoldsForAllExponents .complex := rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
