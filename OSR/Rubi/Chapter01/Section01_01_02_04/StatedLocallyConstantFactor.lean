module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section

/-! # Rubi section 1.1.2.4: a locally constant factor taken out of the integral (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.4 #29 -/
def rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "p", "c", "d"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "d")) (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 4))))]
  priority := 200525
  description := "RUBI 1.1.2.4 #29"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:29" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m#29"

/-- The heads `rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.2.4 #31 -/
def rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.var "b") (.fn "k" (.args [(.var "p")])))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["e", "m", "b", "p", "c", "d", "q"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .or (.int (.var "m")) (.gt (.var "e") (.int 0)),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 200527
  description := "RUBI 1.1.2.4 #31"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:31" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m#31"

/-- The heads `rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
