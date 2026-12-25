module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To109AndUnreleasedRules090To091AndVersion4_16Rules007To066
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.Provenance
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrinomialProducts

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with NeQ[Multiply[d, e], 0]; NeQ[Multiply[d, e, Power[f, 2]], 0] (numerically checked) -/
def rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int 0) (.var "m"),
    .ne (.app2 .mul (.var "d") (.var "e")) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int 2))) (.int 0)]
  priority := 9049
  description := "rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with NeQ[Multiply[d, e], 0]; NeQ[Multiply[d, e, Power[f, 2]], 0] (numerically checked)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:58" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#58"

/-- rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with NeQ[Power[d, 2], 0]; NeQ[Multiply[Power[d, 2], Power[f, 4]], 0] (numerically checked) -/
def rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.pow (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 4))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-2)) (.var "m"),
    .ne (.pow (.var "d") (.int 2)) (.int 0),
    .ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0)]
  priority := 9083
  description := "rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with NeQ[Power[d, 2], 0]; NeQ[Multiply[Power[d, 2], Power[f, 4]], 0] (numerically checked)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:56" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#56"

/-- rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with NeQ[Multiply[d, e], 0]; NeQ[Multiply[d, e, Power[f, 2]], 0] (numerically checked) -/
def rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.int 0) (.var "m"),
    .ne (.app2 .mul (.var "d") (.var "e")) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int 2))) (.int 0)]
  priority := 9096
  description := "rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with NeQ[Multiply[d, e], 0]; NeQ[Multiply[d, e, Power[f, 2]], 0] (numerically checked)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:57" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#57"

/-- rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with NeQ[Power[d, 2], 0]; NeQ[Multiply[Power[d, 2], Power[f, 4]], 0] (numerically checked) -/
def rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.pow (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 4))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.int (-2)) (.var "m"),
    .ne (.pow (.var "d") (.int 2)) (.int 0),
    .ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0)]
  priority := 9114
  description := "rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with NeQ[Power[d, 2], 0]; NeQ[Multiply[Power[d, 2], Power[f, 4]], 0] (numerically checked)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:55" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#55"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section01_02_02_04.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 3] -/
def rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 4))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 2),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 3)]
  priority := 9311
  description := "rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 3]"
  provenance := Section01_02_02_04.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:59" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#59"

/-- rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 3] -/
def rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "f") (.int 4))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 2),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 3)]
  priority := 9312
  description := "rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 3]"
  provenance := Section01_02_02_04.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:60" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#60"

/-- rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 1] -/
def rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")) (.pow (.var "f") (.int 2))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1)]
  priority := 9313
  description := "rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 1]"
  provenance := Section01_02_02_04.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:61" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#61"

/-- rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 1] -/
def rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")) (.pow (.var "f") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1)]
  priority := 9314
  description := "rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 1]"
  provenance := Section01_02_02_04.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:62" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#62"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  have gm := hc (.gt (.var "m") (.int 3)) (by simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by push_cast; simpa using gp)
  have hk : 3 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by push_cast; simpa using gm)
  have hA := hc (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hD : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 ≠ 0 := by
    intro h0; apply hA; linear_combination h0
  have em : I.toInt? (env "m" + -1 * 4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em' : I.toInt? (env "m" + -4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em'' : I.toInt? (env "m" - 4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hks : ¬ k - 4 < 0 := by omega
  have hq0 : q < 0 := by omega
  have hq1 : q + 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body →
      (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, hk0, hq0, Toolkit.toInt_neg_one] at h
    first | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1 hq0, h.2⟩ | exact ⟨h.1 hq0, h.2⟩ | exact ⟨h.2.1, h.2.2⟩ | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_p, em, em', em'', ep, hks, hq0, hq1, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, h1, h2]
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, hA]
  · simp only [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hP0, hE0⟩ := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - 4) * (env "a" * env "d" + (env "b" * env "d" + -1 * env "a" * env "e") * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_p, em, em', em'', Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k - 4) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q + 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_p, em, em', em'', ep, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body = (env "f" * t) ^ k * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, hk_m, hk_p, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result) =
        fun w => -1 * env "f" ^ 4 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + env "d" ^ 2 * env "f" ^ 4 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hsplit : (env "f" * t) ^ k = (env "f" * t) ^ (k - 4) * (env "f" * t) ^ (4 : ℕ) := by
      rw [← zpow_natCast, ← zpow_add' (a := env "f" * t) (m := k - 4) (n := ((4 : ℕ) : ℤ)) (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hsplit, Toolkit.zpow_add_one_of _ (q) (Or.inl hP0)]
    generalize (env "f" * t) ^ (k - 4) = Ek
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q = Qp
    generalize hDe : (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) = Dd at hD ⊢
    field_simp
    subst hDe
    ring

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  have gm := hc (.gt (.var "m") (.int 3)) (by simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by push_cast; simpa using gp)
  have hk : 3 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by push_cast; simpa using gm)
  have hA := hc (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hD : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 ≠ 0 := by
    intro h0; apply hA; linear_combination h0
  have em : I.toInt? (env "m" + -1 * 4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em' : I.toInt? (env "m" + -4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em'' : I.toInt? (env "m" - 4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hks : ¬ k - 4 < 0 := by omega
  have hq0 : q < 0 := by omega
  have hq1 : q + 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body →
      (env "a" + env "c" * w ^ 4) ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, hk0, hq0, Toolkit.toInt_neg_one] at h
    first | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1 hq0, h.2⟩ | exact ⟨h.1 hq0, h.2⟩ | exact ⟨h.2.1, h.2.2⟩ | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_p, em, em', em'', ep, hks, hq0, hq1, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, h1, h2]
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, hA]
  · simp only [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hP0, hE0⟩ := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - 4) * (env "d" + -1 * env "e" * t ^ 2) * (env "a" + env "c" * t ^ 4) ^ q) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_p, em, em', em'', Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k - 4) * (env "a" + env "c" * t ^ 4) ^ (q + 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_p, em, em', em'', ep, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body = (env "f" * t) ^ k * (env "a" + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, hk_m, hk_p, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result) =
        fun w => -1 * env "a" * env "f" ^ 4 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + env "d" ^ 2 * env "f" ^ 4 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hsplit : (env "f" * t) ^ k = (env "f" * t) ^ (k - 4) * (env "f" * t) ^ (4 : ℕ) := by
      rw [← zpow_natCast, ← zpow_add' (a := env "f" * t) (m := k - 4) (n := ((4 : ℕ) : ℤ)) (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hsplit, Toolkit.zpow_add_one_of _ (q) (Or.inl hP0)]
    generalize (env "f" * t) ^ (k - 4) = Ek
    generalize (env "a" + env "c" * t ^ 4) ^ q = Qp
    generalize hDe : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) = Dd at hD ⊢
    field_simp
    subst hDe
    ring

theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  have gm := hc (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by push_cast; simpa using gp)
  have hk : 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by push_cast; simpa using gm)
  have hA := hc (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hD : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 ≠ 0 := by
    intro h0; apply hA; linear_combination h0
  have em : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em'' : I.toInt? (env "m" - 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hks : ¬ k - 2 < 0 := by omega
  have hq0 : q < 0 := by omega
  have hq1 : q + 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body →
      (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, hk0, hq0, Toolkit.toInt_neg_one] at h
    first | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1 hq0, h.2⟩ | exact ⟨h.1 hq0, h.2⟩ | exact ⟨h.2.1, h.2.2⟩ | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_p, em, em', em'', ep, hks, hq0, hq1, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, h1, h2]
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, hA]
  · simp only [rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hP0, hE0⟩ := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - 2) * (env "a" * env "e" + env "c" * env "d" * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_p, em, em', em'', Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k - 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q + 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_p, em, em', em'', ep, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body = (env "f" * t) ^ k * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, hk_m, hk_p, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result) =
        fun w => env "f" ^ 2 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + -1 * env "d" * env "e" * env "f" ^ 2 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hsplit : (env "f" * t) ^ k = (env "f" * t) ^ (k - 2) * (env "f" * t) ^ (2 : ℕ) := by
      rw [← zpow_natCast, ← zpow_add' (a := env "f" * t) (m := k - 2) (n := ((2 : ℕ) : ℤ)) (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hsplit, Toolkit.zpow_add_one_of _ (q) (Or.inl hP0)]
    generalize (env "f" * t) ^ (k - 2) = Ek
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q = Qp
    generalize hDe : (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) = Dd at hD ⊢
    field_simp
    subst hDe
    ring

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  have gm := hc (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by push_cast; simpa using gp)
  have hk : 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by push_cast; simpa using gm)
  have hA := hc (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hD : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 ≠ 0 := by
    intro h0; apply hA; linear_combination h0
  have em : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em'' : I.toInt? (env "m" - 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hks : ¬ k - 2 < 0 := by omega
  have hq0 : q < 0 := by omega
  have hq1 : q + 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body →
      (env "a" + env "c" * w ^ 4) ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, hk0, hq0, Toolkit.toInt_neg_one] at h
    first | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1 hq0, h.2⟩ | exact ⟨h.1 hq0, h.2⟩ | exact ⟨h.2.1, h.2.2⟩ | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_p, em, em', em'', ep, hks, hq0, hq1, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, h1, h2]
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, hA]
  · simp only [rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hP0, hE0⟩ := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - 2) * (env "a" * env "e" + env "c" * env "d" * t ^ 2) * (env "a" + env "c" * t ^ 4) ^ q) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_p, em, em', em'', Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k - 2) * (env "a" + env "c" * t ^ 4) ^ (q + 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_p, em, em', em'', ep, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body = (env "f" * t) ^ k * (env "a" + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, hk_m, hk_p, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result) =
        fun w => env "f" ^ 2 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + -1 * env "d" * env "e" * env "f" ^ 2 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hsplit : (env "f" * t) ^ k = (env "f" * t) ^ (k - 2) * (env "f" * t) ^ (2 : ℕ) := by
      rw [← zpow_natCast, ← zpow_add' (a := env "f" * t) (m := k - 2) (n := ((2 : ℕ) : ℤ)) (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hsplit, Toolkit.zpow_add_one_of _ (q) (Or.inl hP0)]
    generalize (env "f" * t) ^ (k - 2) = Ek
    generalize (env "a" + env "c" * t ^ 4) ^ q = Qp
    generalize hDe : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) = Dd at hD ⊢
    field_simp
    subst hDe
    ring

theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .real := rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .complex := rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .real := rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .complex := rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .real := rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .complex := rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .real := rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .complex := rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, b = -1, c = 1, e = -1, f = 1, m = -1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r57_counterexample_real and rubi1224r57_counterexample_complex). The isolated converted rule needs an additional condition that this migration does not add. -/
theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_not_holds_real_integer_exponents : ¬ rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -1 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -1 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

/-- counterexample: at a = 1, b = -1, c = 1, e = -1, f = 1, m = -1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r57_counterexample_real and rubi1224r57_counterexample_complex). The isolated converted rule needs an additional condition that this migration does not add. -/
theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_not_holds_complex_integer_exponents : ¬ rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -1 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -1 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

/-- counterexample: at a = -1, c = 1, e = -1, f = 1, m = -1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r58_counterexample_real and rubi1224r58_counterexample_complex). The isolated converted rule needs an additional condition that this migration does not add. -/
theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_not_holds_real_integer_exponents : ¬ rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -1 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -1 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

/-- counterexample: at a = -1, c = 1, e = -1, f = 1, m = -1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r58_counterexample_real and rubi1224r58_counterexample_complex). The isolated converted rule needs an additional condition that this migration does not add. -/
theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_not_holds_complex_integer_exponents : ¬ rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -1 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -1 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, b = -3, c = 1, e = -3, f = 1, m = -3, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r55_counterexample_real and rubi1224r55_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_not_holds_real_integer_exponents : ¬ rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -3 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -3 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, assignmentWithIntegralValues] at h <;> norm_num at h

/-- counterexample: at a = 1, b = -3, c = 1, e = -3, f = 1, m = -3, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r55_counterexample_real and rubi1224r55_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_not_holds_complex_integer_exponents : ¬ rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -3 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -3 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, assignmentWithIntegralValues] at h <;> norm_num at h

/-- counterexample: at a = -3, c = 1, e = -3, f = 1, m = -3, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r56_counterexample_real and rubi1224r56_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_not_holds_real_integer_exponents : ¬ rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -3 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -3 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, assignmentWithIntegralValues] at h <;> norm_num at h

/-- counterexample: at a = -3, c = 1, e = -3, f = 1, m = -3, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r56_counterexample_real and rubi1224r56_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_not_holds_complex_integer_exponents : ¬ rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -3 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -3 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, assignmentWithIntegralValues] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.2.4 #55**: partial fractions in `x²` with the converted conditions. -/
theorem rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "d" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "d") (.int 2)) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hW2 : (env "d" ^ 2 * env "f" ^ 4) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two, toInt_four_eq_some] using h
  have hf0 : env "f" ≠ 0 := fun h => hW2 (by rw [h]; ring)
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  have hgm := hc (.gt (.int (-2)) (.var "m")) (by simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq1 : 0 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hk0 : k < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-2 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgm
    have := (hlt _ _).1 h'
    have : k < -2 := by exact_mod_cast this
    omega
  have e3 : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e6 : I.toInt? (env "m" + 4) = some (k + 4) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body →
      w ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one] at h
    constructor <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, hkm, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, hf0, hw0]
      first | done | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, e6, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one, hf0, hw0, hB0]
      first | done | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, toInt_four_eq_some]
      first | done | exact ⟨hW1, hW2⟩ | tauto | simp_all
  · simp only [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "a" * env "d" + (env "b" * env "d" + -1 * env "a" * env "e") * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hkm, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k + 4) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e6, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body =
        (env "f" * t) ^ k * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, hkm, hkp, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result) =
        fun w => 1 * (env "d" ^ 2)⁻¹ * Φ "I1" w + (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) * ((env "d" ^ 2 * env "f" ^ 4))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, toInt_four_eq_some]
      try ring
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYA : (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q = (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have hFs : (env "f" * t) ^ (k + 4) = (env "f" * t) ^ k * (env "f" * t) ^ 4 := by
      rw [zpow_add₀ (mul_ne_zero hf0 ht.1)]; norm_cast
    rw [hYA, hFs]
    have hB : (env "d" + env "e" * t ^ 2) * (env "d" + env "e" * t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    have hu1 : env "d" ^ 2 * (env "d" ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hW1
    have hu2 : (env "d" ^ 2 * env "f" ^ 4) * ((env "d" ^ 2 * env "f" ^ 4))⁻¹ = 1 := mul_inv_cancel₀ hW2
    generalize (env "f" * t) ^ k = C
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1) = Y
    generalize (env "d" + env "e" * t ^ 2)⁻¹ = Bi at hB ⊢
    generalize (env "d" ^ 2)⁻¹ = u1 at hu1 ⊢
    generalize ((env "d" ^ 2 * env "f" ^ 4))⁻¹ = u2 at hu2 ⊢
    linear_combination (C * Y) * ((-(1) * u1 * (env "a" * env "d" + (env "b" * env "d" + -1 * env "a" * env "e") * t ^ 2)) * hB +
      ((env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) * Bi - (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) * t ^ 4 * Bi * env "f" ^ 4 * u2) * hu1 +
      ((env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) * t ^ 4 * Bi * u1) * hu2)

theorem rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .real :=
  rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .complex :=
  rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

/-- **1.2.2.4 #56**: partial fractions in `x²` with the converted conditions. -/
theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "d" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "d") (.int 2)) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hW2 : (env "d" ^ 2 * env "f" ^ 4) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two, toInt_four_eq_some] using h
  have hf0 : env "f" ≠ 0 := fun h => hW2 (by rw [h]; ring)
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  have hgm := hc (.gt (.int (-2)) (.var "m")) (by simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq1 : 0 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hk0 : k < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-2 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgm
    have := (hlt _ _).1 h'
    have : k < -2 := by exact_mod_cast this
    omega
  have e3 : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e6 : I.toInt? (env "m" + 4) = some (k + 4) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body →
      w ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one] at h
    constructor <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, hkm, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, hf0, hw0]
      first | done | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, e6, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one, hf0, hw0, hB0]
      first | done | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, toInt_four_eq_some]
      first | done | exact ⟨hW1, hW2⟩ | tauto | simp_all
  · simp only [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + -1 * env "e" * t ^ 2) * (env "a" + env "c" * t ^ 4) ^ (q - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hkm, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k + 4) * (env "a" + env "c" * t ^ 4) ^ (q - 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e6, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body =
        (env "f" * t) ^ k * (env "a" + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, hkm, hkp, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result) =
        fun w => env "a" * (env "d" ^ 2)⁻¹ * Φ "I1" w + (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * ((env "d" ^ 2 * env "f" ^ 4))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, toInt_four_eq_some]
      try ring
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYA : (env "a" + env "c" * t ^ 4) ^ q = (env "a" + env "c" * t ^ 4) ^ (q - 1) * (env "a" + env "c" * t ^ 4) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have hFs : (env "f" * t) ^ (k + 4) = (env "f" * t) ^ k * (env "f" * t) ^ 4 := by
      rw [zpow_add₀ (mul_ne_zero hf0 ht.1)]; norm_cast
    rw [hYA, hFs]
    have hB : (env "d" + env "e" * t ^ 2) * (env "d" + env "e" * t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    have hu1 : env "d" ^ 2 * (env "d" ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hW1
    have hu2 : (env "d" ^ 2 * env "f" ^ 4) * ((env "d" ^ 2 * env "f" ^ 4))⁻¹ = 1 := mul_inv_cancel₀ hW2
    generalize (env "f" * t) ^ k = C
    generalize (env "a" + env "c" * t ^ 4) ^ (q - 1) = Y
    generalize (env "d" + env "e" * t ^ 2)⁻¹ = Bi at hB ⊢
    generalize (env "d" ^ 2)⁻¹ = u1 at hu1 ⊢
    generalize ((env "d" ^ 2 * env "f" ^ 4))⁻¹ = u2 at hu2 ⊢
    linear_combination (C * Y) * ((-(env "a") * u1 * (env "d" + -1 * env "e" * t ^ 2)) * hB +
      ((env "a" + env "c" * t ^ 4) * Bi - (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * t ^ 4 * Bi * env "f" ^ 4 * u2) * hu1 +
      ((env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * t ^ 4 * Bi * u1) * hu2)

theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .real :=
  rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .complex :=
  rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

/-- **1.2.2.4 #57**: partial fractions in `x²` with the converted conditions. -/
theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : (env "d" * env "e") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.var "e")) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hW2 : ((env "d" * env "e") * env "f" ^ 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int 2))) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two, toInt_four_eq_some] using h
  have hf0 : env "f" ≠ 0 := fun h => hW2 (by rw [h]; ring)
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  have hgm := hc (.gt (.int 0) (.var "m")) (by simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq1 : 0 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hk0 : k < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((k : ℚ) : 𝕜) ((((0 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgm
    have := (hlt _ _).1 h'
    have : k < 0 := by exact_mod_cast this
    omega
  have e3 : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e6 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body →
      w ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one] at h
    constructor <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, hkm, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, hf0, hw0]
      first | done | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, e6, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one, hf0, hw0, hB0]
      first | done | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, toInt_four_eq_some]
      first | done | exact ⟨hW1, hW2⟩ | tauto | simp_all
  · simp only [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "a" * env "e" + env "c" * env "d" * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hkm, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k + 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e6, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body =
        (env "f" * t) ^ k * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, hkm, hkp, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result) =
        fun w => 1 * ((env "d" * env "e"))⁻¹ * Φ "I1" w + (-1 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)) * (((env "d" * env "e") * env "f" ^ 2))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, toInt_four_eq_some]
      try ring
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYA : (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q = (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have hFs : (env "f" * t) ^ (k + 2) = (env "f" * t) ^ k * (env "f" * t) ^ 2 := by
      rw [zpow_add₀ (mul_ne_zero hf0 ht.1)]; norm_cast
    rw [hYA, hFs]
    have hB : (env "d" + env "e" * t ^ 2) * (env "d" + env "e" * t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    have hu1 : (env "d" * env "e") * ((env "d" * env "e"))⁻¹ = 1 := mul_inv_cancel₀ hW1
    have hu2 : ((env "d" * env "e") * env "f" ^ 2) * (((env "d" * env "e") * env "f" ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hW2
    generalize (env "f" * t) ^ k = C
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1) = Y
    generalize (env "d" + env "e" * t ^ 2)⁻¹ = Bi at hB ⊢
    generalize ((env "d" * env "e"))⁻¹ = u1 at hu1 ⊢
    generalize (((env "d" * env "e") * env "f" ^ 2))⁻¹ = u2 at hu2 ⊢
    linear_combination (C * Y) * ((-(1) * u1 * (env "a" * env "e" + env "c" * env "d" * t ^ 2)) * hB +
      ((env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) * Bi - (-1 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)) * t ^ 2 * Bi * env "f" ^ 2 * u2) * hu1 +
      ((-1 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)) * t ^ 2 * Bi * u1) * hu2)

theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .real :=
  rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .complex :=
  rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

/-- **1.2.2.4 #58**: partial fractions in `x²` with the converted conditions. -/
theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : (env "d" * env "e") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.var "e")) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hW2 : ((env "d" * env "e") * env "f" ^ 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int 2))) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two, toInt_four_eq_some] using h
  have hf0 : env "f" ≠ 0 := fun h => hW2 (by rw [h]; ring)
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  have hgm := hc (.gt (.int 0) (.var "m")) (by simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq1 : 0 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hk0 : k < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((k : ℚ) : 𝕜) ((((0 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgm
    have := (hlt _ _).1 h'
    have : k < 0 := by exact_mod_cast this
    omega
  have e3 : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e6 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body →
      w ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one] at h
    constructor <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, hkm, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, hf0, hw0]
      first | done | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, e6, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one, hf0, hw0, hB0]
      first | done | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, toInt_four_eq_some]
      first | done | exact ⟨hW1, hW2⟩ | tauto | simp_all
  · simp only [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "a" * env "e" + env "c" * env "d" * t ^ 2) * (env "a" + env "c" * t ^ 4) ^ (q - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hkm, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k + 2) * (env "a" + env "c" * t ^ 4) ^ (q - 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e6, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body =
        (env "f" * t) ^ k * (env "a" + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, hkm, hkp, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result) =
        fun w => 1 * ((env "d" * env "e"))⁻¹ * Φ "I1" w + (-1 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)) * (((env "d" * env "e") * env "f" ^ 2))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, toInt_four_eq_some]
      try ring
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYA : (env "a" + env "c" * t ^ 4) ^ q = (env "a" + env "c" * t ^ 4) ^ (q - 1) * (env "a" + env "c" * t ^ 4) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have hFs : (env "f" * t) ^ (k + 2) = (env "f" * t) ^ k * (env "f" * t) ^ 2 := by
      rw [zpow_add₀ (mul_ne_zero hf0 ht.1)]; norm_cast
    rw [hYA, hFs]
    have hB : (env "d" + env "e" * t ^ 2) * (env "d" + env "e" * t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    have hu1 : (env "d" * env "e") * ((env "d" * env "e"))⁻¹ = 1 := mul_inv_cancel₀ hW1
    have hu2 : ((env "d" * env "e") * env "f" ^ 2) * (((env "d" * env "e") * env "f" ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hW2
    generalize (env "f" * t) ^ k = C
    generalize (env "a" + env "c" * t ^ 4) ^ (q - 1) = Y
    generalize (env "d" + env "e" * t ^ 2)⁻¹ = Bi at hB ⊢
    generalize ((env "d" * env "e"))⁻¹ = u1 at hu1 ⊢
    generalize (((env "d" * env "e") * env "f" ^ 2))⁻¹ = u2 at hu2 ⊢
    linear_combination (C * Y) * ((-(1) * u1 * (env "a" * env "e" + env "c" * env "d" * t ^ 2)) * hB +
      ((env "a" + env "c" * t ^ 4) * Bi - (-1 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)) * t ^ 2 * Bi * env "f" ^ 2 * u2) * hu1 +
      ((-1 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)) * t ^ 2 * Bi * u1) * hu2)

theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .real :=
  rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .complex :=
  rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #63: splitting into two integrals. -/
theorem rubi01_02_02_04Version4_16Rule063XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule063XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.conditions
      rubi01_02_02_04Version4_16Rule063XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_04Version4_16Rule063XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result
      rubi01_02_02_04Version4_16Rule063XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule063XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hk2⟩ := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * x ^ 2 + c * x ^ 4) 2 = 0 ∨ P.powDefined
    (I.root (a + b * x ^ 2 + c * x ^ 4) 2) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + b * t ^ 2 + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem rubi01_02_02_04Version4_16Rule063XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_04Version4_16Rule063XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule063XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule063XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex : rubi01_02_02_04Version4_16Rule063XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  rubi01_02_02_04Version4_16Rule063XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 1.2.2.4 #64: splitting into two integrals. -/
theorem rubi01_02_02_04Version4_16Rule064XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule064XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions
      rubi01_02_02_04Version4_16Rule064XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.body rubi01_02_02_04Version4_16Rule064XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result
      rubi01_02_02_04Version4_16Rule064XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule064XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hk2⟩ := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + c * x ^ 4) 2 = 0 ∨ P.powDefined (I.root (a + c * x ^ 4) 2)
    (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi01_02_02_04Version4_16Rule064XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real : rubi01_02_02_04Version4_16Rule064XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule064XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule064XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex : rubi01_02_02_04Version4_16Rule064XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex :=
  rubi01_02_02_04Version4_16Rule064XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 1.2.2.4 #65: splitting into two integrals. -/
theorem rubi01_02_02_04Version4_16Rule065XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule065XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.conditions
      rubi01_02_02_04Version4_16Rule065XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_04Version4_16Rule065XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result
      rubi01_02_02_04Version4_16Rule065XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule065XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hk1 := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * x ^ 2 + c * x ^ 4) 2 = 0 ∨ P.powDefined
    (I.root (a + b * x ^ 2 + c * x ^ 4) 2) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + b * t ^ 2 + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi01_02_02_04Version4_16Rule065XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_04Version4_16Rule065XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule065XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule065XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex : rubi01_02_02_04Version4_16Rule065XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  rubi01_02_02_04Version4_16Rule065XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 1.2.2.4 #66: splitting into two integrals. -/
theorem rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions
      rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.body rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result
      rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hk1 := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + c * x ^ 4) 2 = 0 ∨ P.powDefined (I.root (a + c * x ^ 4) 2)
    (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real : rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex : rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex :=
  rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  have h1 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have ha : a ≠ 0 := by tauto
  have hk : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  obtain ⟨hD, hs⟩ : d + e * x ^ 2 ≠ 0 ∧ I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have hDs := mul_ne_zero hD hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hs1 := L.root_sq _ h1
  clear hc hv hF h1
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1
  have hk1 : a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) ≠ 0 := fun h => hk (by linear_combination h)
  have hk2 := right_ne_zero_of_mul hk1
  have hk3 : a * q ^ 2 * d ^ 2 + -1 * a * e ^ 2 = a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) := by ring
  rw [hk3]
  clear hk hk1 hk3 hDs
  generalize I.root (a + b * x ^ 2 + a * q ^ 2 * x ^ 4) 2 = s at *
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : q ^ 2 * d ^ 2 + -1 * e ^ 2 = N at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.body rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  have h1 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have ha : a ≠ 0 := by tauto
  have hk : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  obtain ⟨hD, hs⟩ : d + e * x ^ 2 ≠ 0 ∧ I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have hDs := mul_ne_zero hD hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hs1 := L.root_sq _ h1
  clear hc hv hF h1
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1
  have hk1 : a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) ≠ 0 := fun h => hk (by linear_combination h)
  have hk2 := right_ne_zero_of_mul hk1
  have hk3 : a * q ^ 2 * d ^ 2 + -1 * a * e ^ 2 = a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) := by ring
  rw [hk3]
  clear hk hk1 hk3 hDs
  generalize I.root (a + a * q ^ 2 * x ^ 4) 2 = s at *
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : q ^ 2 * d ^ 2 + -1 * e ^ 2 = N at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04UnreleasedRule091XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #55: one division step by `d + e x^2`. -/
theorem rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, hd2, hf4⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  have hd : d ≠ 0 := fun h => hd2 (by simp [h])
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d ^ 2)⁻¹)).add (h2.const_mul ((c * d ^ 2 + -(b * d * e) + a * e ^ 2) *
    (d ^ 2 * f ^ 4)⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (4) hX0 (show m + 4 = m + ((4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #56: one division step by `d + e x^2`, `b = 0`. -/
theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, hd2, hf4⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  have hd : d ≠ 0 := fun h => hd2 (by simp [h])
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (a * (d ^ 2)⁻¹)).add (h2.const_mul
    ((c * d ^ 2 + a * e ^ 2) * (d ^ 2 * f ^ 4)⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (4) hX0 (show m + 4 = m + ((4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #57: one division step by `d + e x^2`. -/
theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨hd, he⟩, hf2⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d * e)⁻¹)).add (h2.const_mul (-((c * d ^ 2 + -(b * d * e) + a * e ^ 2) *
    (d * e * f ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #58: one division step by `d + e x^2`, `b = 0`. -/
theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, ⟨hd, he⟩, hf2⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d * e)⁻¹)).add (h2.const_mul (-((c * d ^ 2 + a * e ^ 2) *
    (d * e * f ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #59: one division step by `d + e x^2`. -/
theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, hr, -⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (-(f ^ 4 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹))).add
    (h2.const_mul (d ^ 2 * f ^ 4 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-4) hX0 (show m + -4 = m + ((-4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #60: one division step by `d + e x^2`, `b = 0`. -/
theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, hr, -⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (-(a * f ^ 4 * (c * d ^ 2 + a * e ^ 2)⁻¹))).add
    (h2.const_mul (d ^ 2 * f ^ 4 * (c * d ^ 2 + a * e ^ 2)⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-4) hX0 (show m + -4 = m + ((-4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #61: one division step by `d + e x^2`. -/
theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, hr, -⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (f ^ 2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹)).add
    (h2.const_mul (-(d * e * f ^ 2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #62: one division step by `d + e x^2`, `b = 0`. -/
theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, hr, -⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (f ^ 2 * (c * d ^ 2 + a * e ^ 2)⁻¹)).add
    (h2.const_mul (-(d * e * f ^ 2 * (c * d ^ 2 + a * e ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
