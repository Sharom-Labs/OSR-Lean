module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.3.4 u (a+b arctanh(c x))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 7.3.4 #113 -/
def rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts : CalculusRule where
  id := "integration.rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:113"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  priority := 207456
  description := "Rubi 4.17.3.0 7.3.4 #113"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#113"

/-- The heads `rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.4 #114 -/
def rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts : CalculusRule where
  id := "integration.rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:114"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  priority := 207457
  description := "Rubi 4.17.3.0 7.3.4 #114"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#114"

/-- The heads `rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #154 -/
def rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts : CalculusRule where
  id := "integration.rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:154"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  priority := 207513
  description := "RUBI 7.3.4 #154"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:154" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#154"

/-- The heads `rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #155 -/
def rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts : CalculusRule where
  id := "integration.rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:155"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  priority := 207514
  description := "RUBI 7.3.4 #155"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:155" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#155"

/-- The heads `rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.heads : List HeadSemantics := []

end

end OSR.Rubi
