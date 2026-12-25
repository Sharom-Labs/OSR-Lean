module

public import OSR.Toolkit.AbsoluteRatios
public import OSR.Toolkit.SubstitutionValues
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.5.2.2: substitutions with absolute values in the factor -/

namespace OSR.Rubi.S4_5_2_2

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.2.2 #12, with absolute values -/
def rule12_real_form : CRule where
  id := "integration.rubi_4_5_2_2_r12_real_form"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:12"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .abs (.app2 .mul (.var "a") (.var "c")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))) (.pow (.app2 .root (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0)]
  substs := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 19032
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:12" "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#12"
  description := "RUBI 4.5.2.2 #12, with absolute values"

/-- The heads `rule12_real_form` uses, with their registered meanings. -/
noncomputable def rule12_real_form.heads : List OSR.HeadSem := []

/-- RUBI 4.5.2.2 #15, with absolute values -/
def rule15_real_form : CRule where
  id := "integration.rubi_4_5_2_2_r15_real_form"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .abs (.app2 .mul (.var "a") (.var "c")))) (.var "g")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "p") (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))) (.pow (.app2 .root (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0)]
  substs := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p"]
  priority := 19672
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:15" "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#15"
  description := "RUBI 4.5.2.2 #15, with absolute values"

/-- The heads `rule15_real_form` uses, with their registered meanings. -/
noncomputable def rule15_real_form.heads : List OSR.HeadSem := []

/-- RUBI 4.5.2.2 #38, with absolute values -/
def rule38_real_form : CRule where
  id := "integration.rubi_4_5_2_2_r38_real_form"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:38"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "g")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "p") (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))) (.pow (.app2 .root (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "x"))))) (.int 2)) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0)]
  excluded := [(.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  substs := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p"]
  priority := 19673
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:38" "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#38"
  description := "RUBI 4.5.2.2 #38, with absolute values"

/-- The heads `rule38_real_form` uses, with their registered meanings. -/
noncomputable def rule38_real_form.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_5_2_2
