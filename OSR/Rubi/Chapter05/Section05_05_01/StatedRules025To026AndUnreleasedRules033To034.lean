module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.5.1 u (a+b arcsec(c x))^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 5.5.1 #25 -/
def rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts : CalculusRule where
  id := "integration.rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m:25"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "p", "a", "b", "c"]
  offCutComplex := [(.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))]
  priority := 206550
  description := "Rubi 4.17.3.0 5.5.1 #25"
  provenance := releaseProvenance "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#25"

/-- The heads `rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts` uses, with their registered meanings. -/
noncomputable def rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.5.1 #26 -/
def rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts : CalculusRule where
  id := "integration.rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m:26"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "p", "a", "b", "c"]
  offCutComplex := [(.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))]
  priority := 206551
  description := "Rubi 4.17.3.0 5.5.1 #26"
  provenance := releaseProvenance "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#26"

/-- The heads `rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts` uses, with their registered meanings. -/
noncomputable def rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.heads : List HeadSemantics := []

/-- RUBI 5.5.1 #33 -/
def rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts : CalculusRule where
  id := "integration.rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:33"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "p", "a", "b", "c"]
  offCutComplex := [(.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))]
  priority := 206564
  description := "RUBI 5.5.1 #33"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:33" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#33"

/-- The heads `rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts` uses, with their registered meanings. -/
noncomputable def rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.heads : List HeadSemantics := []

/-- RUBI 5.5.1 #34 -/
def rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts : CalculusRule where
  id := "integration.rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:34"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "p", "a", "b", "c"]
  offCutComplex := [(.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))]
  priority := 206565
  description := "RUBI 5.5.1 #34"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:34" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#34"

/-- The heads `rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts` uses, with their registered meanings. -/
noncomputable def rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.heads : List HeadSemantics := []

end

end OSR.Rubi
