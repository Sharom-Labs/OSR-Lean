module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section

/-! # Rubi section 4.1.6: substitutions with the tangent or the cotangent of a half angle -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.6 #54, where the sine of the half angle is not 0 -/
def rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero : CalculusRule where
  id := "integration.rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:54"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "f" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "c") (.fn "f" (.args [(.var "d"), (.var "e")]))) (.var "x"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.int 2) (.int (-1))))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "c"]
  conditions := [.eq (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  excluded := [(.app1 .sin (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.int 2) (.int (-1)))))]
  priority := 204326
  description := "RUBI 4.1.6 #54, where the sine of the half angle is not 0"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:54" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#54"

/-- The heads `rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.heads : List HeadSemantics := []

/-- RUBI 4.1.6 #55, where the cosine of the half angle is not 0 -/
def rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero : CalculusRule where
  id := "integration.rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:55"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "d"), (.var "e")]))) (.var "x"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.const .pi) (.pow (.int 4) (.int (-1)))))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "c"]
  conditions := [.eq (.app2 .add (.var "a") (.var "c")) (.int 0),
    .ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.const .pi) (.pow (.int 4) (.int (-1))))))]
  priority := 204327
  description := "RUBI 4.1.6 #55, where the cosine of the half angle is not 0"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:55" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#55"

/-- The heads `rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.heads : List HeadSemantics := []

/-- RUBI 4.1.6 #56, where the sine of the half angle is not 0 -/
def rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero : CalculusRule where
  id := "integration.rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:56"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "f" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "d"), (.var "e")]))) (.var "x"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.const .pi) (.pow (.int 4) (.int (-1)))))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "c"]
  conditions := [.eq (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "c"))) (.int 0),
    .ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.const .pi) (.pow (.int 4) (.int (-1))))))]
  priority := 204328
  description := "RUBI 4.1.6 #56, where the sine of the half angle is not 0"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:56" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#56"

/-- The heads `rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.heads : List HeadSemantics := []

/-- RUBI 4.1.6 #57, where the cosine of the half angle is not 0 -/
def rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero : CalculusRule where
  id := "integration.rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:57"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "f" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.fn "f" (.args [(.var "d"), (.var "e")]))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.int 2) (.int (-1))))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "c"]
  conditions := [.ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  excluded := [(.app1 .cos (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.int 2) (.int (-1)))))]
  priority := 204329
  description := "RUBI 4.1.6 #57, where the cosine of the half angle is not 0"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:57" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#57"

/-- The heads `rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.heads : List HeadSemantics := []

end OSR.Rubi
