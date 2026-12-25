module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.5.1 #1 -/
def rubi07_05_01Rule001ArcsechReduction : CalculusRule where
  id := "integration.rubi07_05_01Rule001ArcsechReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:1"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["c"]
  conditions := []
  priority := 207699
  description := "RUBI 7.5.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:1" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#1"

/-- The heads `rubi07_05_01Rule001ArcsechReduction` uses. -/
noncomputable def rubi07_05_01Rule001ArcsechReduction.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #2 -/
def rubi07_05_01Rule002ArccschReduction : CalculusRule where
  id := "integration.rubi07_05_01Rule002ArccschReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["c"]
  priority := 207700
  description := "RUBI 7.5.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:2" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#2"

/-- RUBI 7.5.1 #3 -/
def rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:3"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .sech (.var "x"))) (.app1 .tanh (.var "x"))))]
  substs := [("I1", (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["a", "b", "c", "n"]
  conditions := []
  priority := 207701
  description := "RUBI 7.5.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:3" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#3"

/-- The heads `rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution` uses. -/
noncomputable def rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #4 -/
def rubi07_05_01Rule004PowerOfLinearInArccschSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule004PowerOfLinearInArccschSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:4"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .csch (.var "x"))) (.app1 .coth (.var "x"))))]
  substs := [("I1", (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["a", "b", "c", "n"]
  conditions := []
  priority := 207702
  description := "RUBI 7.5.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:4" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#4"

/-- The heads `rubi07_05_01Rule004PowerOfLinearInArccschSubstitution` uses. -/
noncomputable def rubi07_05_01Rule004PowerOfLinearInArccschSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #5 -/
def rubi07_05_01Rule005LinearInArcsechOverXSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule005LinearInArcsechOverXSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207703
  description := "RUBI 7.5.1 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:5" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#5"

/-- RUBI 7.5.1 #6 -/
def rubi07_05_01Rule006LinearInArccschOverXSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule006LinearInArccschOverXSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207704
  description := "RUBI 7.5.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:6" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#6"

/-- RUBI 7.5.1 #7 -/
def rubi07_05_01Rule007XPowerTimesLinearInArcsechReduction : CalculusRule where
  id := "integration.rubi07_05_01Rule007XPowerTimesLinearInArcsechReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  priority := 207705
  description := "RUBI 7.5.1 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:7" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#7"

/-- The heads `rubi07_05_01Rule007XPowerTimesLinearInArcsechReduction` uses. -/
noncomputable def rubi07_05_01Rule007XPowerTimesLinearInArcsechReduction.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #8 -/
def rubi07_05_01Rule008XPowerTimesLinearInArccschReduction : CalculusRule where
  id := "integration.rubi07_05_01Rule008XPowerTimesLinearInArccschReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2)) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "c"]
  conditions := [.ne (.var "m") (.int (-1))]
  priority := 207706
  description := "RUBI 7.5.1 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:8" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#8"

/-- RUBI 7.5.1 #9 -/
def rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.pow (.app1 .sech (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .tanh (.var "x"))))]
  substs := [("I1", (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["m", "a", "b", "c", "n"]
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0))]
  priority := 207707
  description := "RUBI 7.5.1 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:9" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#9"

/-- The heads `rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution` uses. -/
noncomputable def rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #10 -/
def rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.pow (.app1 .csch (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .coth (.var "x"))))]
  substs := [("I1", (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["m", "a", "b", "c", "n"]
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0))]
  priority := 207708
  description := "RUBI 7.5.1 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:10" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#10"

/-- The heads `rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution` uses. -/
noncomputable def rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #11 -/
def rubi07_05_01Rule011LinearInArcsechOverLinearReduction : CalculusRule where
  id := "integration.rubi07_05_01Rule011LinearInArcsechOverLinearReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app1 .exp (.app2 .mul (.int 2) (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "e") (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1))))))) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1))))))) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x")))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app1 .exp (.app2 .mul (.int 2) (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1))))))) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .defined (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1))))), (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1))))), (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app1 .exp (.app2 .mul (.int 2) (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1)))))]
  priority := 207709
  description := "RUBI 7.5.1 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:11" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#11"

/-- The heads `rubi07_05_01Rule011LinearInArcsechOverLinearReduction` uses. -/
noncomputable def rubi07_05_01Rule011LinearInArcsechOverLinearReduction.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #12 -/
def rubi07_05_01Rule012LinearPowerTimesLinearInArcsechReduction : CalculusRule where
  id := "integration.rubi07_05_01Rule012LinearPowerTimesLinearInArcsechReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207710
  description := "RUBI 7.5.1 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:12" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#12"

/-- The heads `rubi07_05_01Rule012LinearPowerTimesLinearInArcsechReduction` uses. -/
noncomputable def rubi07_05_01Rule012LinearPowerTimesLinearInArcsechReduction.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #13 -/
def rubi07_05_01Rule013LinearInArccschOverLinearReduction : CalculusRule where
  id := "integration.rubi07_05_01Rule013LinearInArccschOverLinearReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))))) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.int 2) (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))))) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1))))),
    ("I3", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.int 2) (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .defined (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))))) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.int 2) (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))))]
  priority := 207711
  description := "RUBI 7.5.1 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:13" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#13"

/-- The heads `rubi07_05_01Rule013LinearInArccschOverLinearReduction` uses. -/
noncomputable def rubi07_05_01Rule013LinearInArccschOverLinearReduction.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #14 -/
def rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction : CalculusRule where
  id := "integration.rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "c"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207712
  description := "RUBI 7.5.1 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:14" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#14"

/-- RUBI 7.5.1 #15 -/
def rubi07_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.var "p")]
  priority := 207715
  description := "RUBI 7.5.1 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:15" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#15"

/-- The heads `rubi07_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution` uses. -/
noncomputable def rubi07_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #16 -/
def rubi07_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.var "p")]
  priority := 207716
  description := "RUBI 7.5.1 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:16" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#16"

/-- The heads `rubi07_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution` uses. -/
noncomputable def rubi07_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #17 -/
def rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.pow (.var "x") (.int 2)) (.int 2))) (.pow (.var "x") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
    .gt (.var "e") (.int 0),
    .gt (.int 0) (.var "d")]
  priority := 207717
  description := "RUBI 7.5.1 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:17" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#17"

/-- The heads `rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution` uses. -/
noncomputable def rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #18 -/
def rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.pow (.var "x") (.int 2)) (.int 2))) (.pow (.var "x") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
    .gt (.var "e") (.int 0),
    .gt (.int 0) (.var "d")]
  priority := 207718
  description := "RUBI 7.5.1 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:18" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#18"

/-- The heads `rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution` uses. -/
noncomputable def rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #19 -/
def rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  priority := 207719
  description := "RUBI 7.5.1 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:19" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#19"

/-- The heads `rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution` uses. -/
noncomputable def rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #20 -/
def rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  priority := 207720
  description := "RUBI 7.5.1 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:20" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#20"

/-- The heads `rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution` uses. -/
noncomputable def rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #21 -/
def rubi07_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsechReduction : CalculusRule where
  id := "integration.rubi07_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsechReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207721
  description := "RUBI 7.5.1 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:21" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#21"

/-- The heads `rubi07_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsechReduction` uses. -/
noncomputable def rubi07_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsechReduction.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #22 -/
def rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction : CalculusRule where
  id := "integration.rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))]
  priority := 207722
  description := "RUBI 7.5.1 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:22" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#22"

/-- The heads `rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction` uses. -/
noncomputable def rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #23 -/
def rubi07_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.var "p")]
  priority := 207725
  description := "RUBI 7.5.1 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:23" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#23"

/-- The heads `rubi07_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution` uses. -/
noncomputable def rubi07_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #24 -/
def rubi07_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.var "p")]
  priority := 207726
  description := "RUBI 7.5.1 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:24" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#24"

/-- The heads `rubi07_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution` uses. -/
noncomputable def rubi07_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #25 -/
def rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.pow (.var "x") (.int 2)) (.int 2))) (.pow (.var "x") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
    .gt (.var "e") (.int 0),
    .gt (.int 0) (.var "d")]
  priority := 207727
  description := "RUBI 7.5.1 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:25" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#25"

/-- The heads `rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution` uses. -/
noncomputable def rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #26 -/
def rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:26"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.pow (.var "x") (.int 2)) (.int 2))) (.pow (.var "x") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
    .gt (.var "e") (.int 0),
    .gt (.int 0) (.var "d")]
  priority := 207728
  description := "RUBI 7.5.1 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:26" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#26"

/-- The heads `rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution` uses. -/
noncomputable def rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #27 -/
def rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  priority := 207729
  description := "RUBI 7.5.1 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:27" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#27"

/-- The heads `rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution` uses. -/
noncomputable def rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #28 -/
def rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution : CalculusRule where
  id := "integration.rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  priority := 207730
  description := "RUBI 7.5.1 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:28" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#28"

/-- The heads `rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution` uses. -/
noncomputable def rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.5.1 #29 -/
def rubi07_05_01Rule035FunctionTimesPowerOfLinearInArcsechUnevaluated : CalculusRule where
  id := "integration.rubi07_05_01Rule035FunctionTimesPowerOfLinearInArcsechUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n"))))]
  independent := ["u", "a", "b", "c", "n"]
  priority := 207733
  description := "RUBI 7.5.1 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:29" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#29"

/-- RUBI 7.5.1 #30 -/
def rubi07_05_01Rule036FunctionTimesPowerOfLinearInArccschUnevaluated : CalculusRule where
  id := "integration.rubi07_05_01Rule036FunctionTimesPowerOfLinearInArccschUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n"))))]
  independent := ["u", "a", "b", "c", "n"]
  priority := 207734
  description := "RUBI 7.5.1 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n:30" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n.m#30"

end

end OSR.Rubi
