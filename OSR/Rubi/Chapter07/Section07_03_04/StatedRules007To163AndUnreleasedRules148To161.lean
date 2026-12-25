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

/-- Rubi 4.17.3.0 7.3.4 #7 -/
def rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts : CalculusRule where
  id := "integration.rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:7"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.var "q") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.int (.var "q")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "q") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207352
  description := "Rubi 4.17.3.0 7.3.4 #7"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#7"

/-- The heads `rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.4 #8 -/
def rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts : CalculusRule where
  id := "integration.rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:8"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.var "q") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.int (.var "q")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "q") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207353
  description := "Rubi 4.17.3.0 7.3.4 #8"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#8"

/-- The heads `rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.4 #9 -/
def rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts : CalculusRule where
  id := "integration.rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:9"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int (-1)),
    .int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .mul (.var "m") (.var "q")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207354
  description := "Rubi 4.17.3.0 7.3.4 #9"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#9"

/-- The heads `rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.4 #10 -/
def rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts : CalculusRule where
  id := "integration.rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:10"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int (-1)),
    .int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .mul (.var "m") (.var "q")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207355
  description := "Rubi 4.17.3.0 7.3.4 #10"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#10"

/-- The heads `rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.4 #49 -/
def rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts : CalculusRule where
  id := "integration.rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:49"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.or (.int (.var "q")) (.int (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207392
  description := "Rubi 4.17.3.0 7.3.4 #49"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#49"

/-- The heads `rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.4 #50 -/
def rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts : CalculusRule where
  id := "integration.rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:50"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.or (.int (.var "q")) (.int (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207393
  description := "Rubi 4.17.3.0 7.3.4 #50"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#50"

/-- The heads `rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #156 -/
def rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:156"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "q"),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.gt (.var "q") (.int 0)) (.int (.var "m")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207460
  description := "RUBI 7.3.4 #156"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:156" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#156"

/-- The heads `rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #157 -/
def rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting : CalculusRule where
  id := "integration.rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:157"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "q"),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.gt (.var "q") (.int 0)) (.int (.var "m")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207461
  description := "RUBI 7.3.4 #157"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:157" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#157"

/-- The heads `rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.4 #156 -/
def rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts : CalculusRule where
  id := "integration.rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:156"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207499
  description := "Rubi 4.17.3.0 7.3.4 #156"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#156"

/-- The heads `rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.4 #157 -/
def rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts : CalculusRule where
  id := "integration.rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:157"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207500
  description := "Rubi 4.17.3.0 7.3.4 #157"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#157"

/-- The heads `rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.4 #158 -/
def rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts : CalculusRule where
  id := "integration.rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:158"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.var "I1")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  priority := 207501
  description := "Rubi 4.17.3.0 7.3.4 #158"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#158"

/-- The heads `rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.4 #159 -/
def rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts : CalculusRule where
  id := "integration.rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:159"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.var "I1")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  priority := 207502
  description := "Rubi 4.17.3.0 7.3.4 #159"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#159"

/-- The heads `rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads : List HeadSemantics := []

/-- RUBI 7.3.1 #166 -/
def rubi07_03_04Rule162FunctionTimesPowerOfLinearInArctanhUnevaluated : CalculusRule where
  id := "integration.rubi07_03_04Rule162FunctionTimesPowerOfLinearInArctanhUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:166"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  independent := ["a", "b", "c", "p"]
  priority := 207505
  description := "RUBI 7.3.1 #166"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:166" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#166"

/-- The heads `rubi07_03_04Rule162FunctionTimesPowerOfLinearInArctanhUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule162FunctionTimesPowerOfLinearInArctanhUnevaluated.heads : List HeadSemantics := []

/-- RUBI 7.3.1 #167 -/
def rubi07_03_04Rule163FunctionTimesPowerOfLinearInArccothUnevaluated : CalculusRule where
  id := "integration.rubi07_03_04Rule163FunctionTimesPowerOfLinearInArccothUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:167"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  independent := ["a", "b", "c", "p"]
  priority := 207506
  description := "RUBI 7.3.1 #167"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:167" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#167"

/-- The heads `rubi07_03_04Rule163FunctionTimesPowerOfLinearInArccothUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule163FunctionTimesPowerOfLinearInArccothUnevaluated.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #148 -/
def rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts : CalculusRule where
  id := "integration.rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:148"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.var "q") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.int (.var "q")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "q") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207507
  description := "RUBI 7.3.4 #148"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:148" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#148"

/-- The heads `rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #149 -/
def rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts : CalculusRule where
  id := "integration.rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:149"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.var "q") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.int (.var "q")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "q") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207508
  description := "RUBI 7.3.4 #149"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:149" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#149"

/-- The heads `rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #150 -/
def rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts : CalculusRule where
  id := "integration.rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:150"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int (-1)),
    .int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .mul (.var "m") (.var "q")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207509
  description := "RUBI 7.3.4 #150"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:150" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#150"

/-- The heads `rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #151 -/
def rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts : CalculusRule where
  id := "integration.rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:151"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int (-1)),
    .int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .mul (.var "m") (.var "q")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207510
  description := "RUBI 7.3.4 #151"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:151" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#151"

/-- The heads `rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #152 -/
def rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts : CalculusRule where
  id := "integration.rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:152"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.or (.int (.var "q")) (.int (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207511
  description := "RUBI 7.3.4 #152"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:152" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#152"

/-- The heads `rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #153 -/
def rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts : CalculusRule where
  id := "integration.rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:153"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.or (.int (.var "q")) (.int (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207512
  description := "RUBI 7.3.4 #153"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:153" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#153"

/-- The heads `rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #158 -/
def rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts : CalculusRule where
  id := "integration.rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:158"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207515
  description := "RUBI 7.3.4 #158"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:158" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#158"

/-- The heads `rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #159 -/
def rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts : CalculusRule where
  id := "integration.rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:159"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207516
  description := "RUBI 7.3.4 #159"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:159" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#159"

/-- The heads `rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #160 -/
def rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts : CalculusRule where
  id := "integration.rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:160"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var "g")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.var "I1")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  priority := 207517
  description := "RUBI 7.3.4 #160"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:160" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#160"

/-- The heads `rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #161 -/
def rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts : CalculusRule where
  id := "integration.rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:161"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var "g")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.var "I1")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  priority := 207518
  description := "RUBI 7.3.4 #161"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:161" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#161"

/-- The heads `rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts` uses, with their registered meanings. -/
noncomputable def rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads : List HeadSemantics := []

end

end OSR.Rubi
