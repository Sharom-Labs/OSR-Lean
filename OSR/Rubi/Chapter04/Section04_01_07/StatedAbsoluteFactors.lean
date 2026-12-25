module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section

/-! # Rubi section 4.1.7: substitutions with absolute values in the factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.7 #49, with absolute values -/
def rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionRealForm : CalculusRule where
  id := "integration.rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionRealForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:49"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.pow (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x")) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "p"]
  priority := 204402
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:49" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#49"
  description := "RUBI 4.1.7 #49, with absolute values"

/-- The heads `rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionRealForm.heads : List HeadSemantics := []

end OSR.Rubi
