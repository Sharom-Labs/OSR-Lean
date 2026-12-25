module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.7.7: powers of a half angle -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.7.7 #28, with an absolute value -/
def rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingRealForm : CalculusRule where
  id := "integration.rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingRealForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.pow (.pow (.app1 .abs (.app1 .cos (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.const .pi)) (.pow (.app2 .mul (.int 4) (.var "g")) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.int 2) (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .abs (.app1 .cos (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.const .pi)) (.pow (.app2 .mul (.int 4) (.var "g")) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["F", "c", "a", "b", "f", "g", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "f") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "g") (.int 2)))) (.int 0),
    .ne (.var "g") (.int 0)]
  priority := 205703
  description := "RUBI 4.7.7 #28, with an absolute value"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:28" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#28"

/-- The heads `rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingRealForm.heads : List HeadSemantics := []

/-- RUBI 4.7.7 #28, off the branch cut of the new base -/
def rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.pow (.pow (.app1 .cos (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.const .pi)) (.pow (.app2 .mul (.int 4) (.var "g")) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.int 2) (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .cos (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.const .pi)) (.pow (.app2 .mul (.int 4) (.var "g")) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["F", "c", "a", "b", "f", "g", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "f") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "g") (.int 2)))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app1 .cos (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.const .pi)) (.pow (.app2 .mul (.int 4) (.var "g")) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1))))))]
  priority := 205703
  description := "RUBI 4.7.7 #28, off the branch cut of the new base"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:28" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#28"

/-- The heads `rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule030ExpTimesPowerOfLinearInSinRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.7 #29, with an absolute value -/
def rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingRealForm : CalculusRule where
  id := "integration.rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingRealForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.pow (.pow (.app1 .abs (.app1 .cos (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.int 2) (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .abs (.app1 .cos (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["F", "c", "a", "b", "f", "g", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0)]
  priority := 205704
  description := "RUBI 4.7.7 #29, with an absolute value"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:29" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#29"

/-- The heads `rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingRealForm.heads : List HeadSemantics := []

/-- RUBI 4.7.7 #29, off the branch cut of the new base -/
def rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.pow (.pow (.app1 .cos (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.int 2) (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .cos (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["F", "c", "a", "b", "f", "g", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app1 .cos (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1))))))]
  priority := 205704
  description := "RUBI 4.7.7 #29, off the branch cut of the new base"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:29" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#29"

/-- The heads `rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule031ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.7 #30, with an absolute value -/
def rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingRealForm : CalculusRule where
  id := "integration.rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingRealForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.pow (.pow (.app1 .abs (.app1 .sin (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.int 2) (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .abs (.app1 .sin (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["F", "c", "a", "b", "f", "g", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.var "f") (.var "g")) (.int 0)]
  priority := 205705
  description := "RUBI 4.7.7 #30, with an absolute value"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:30" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#30"

/-- The heads `rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingRealForm.heads : List HeadSemantics := []

/-- RUBI 4.7.7 #30, off the branch cut of the new base -/
def rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.pow (.pow (.app1 .sin (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.int 2) (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["F", "c", "a", "b", "f", "g", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.var "f") (.var "g")) (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app1 .sin (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1))))))]
  priority := 205705
  description := "RUBI 4.7.7 #30, off the branch cut of the new base"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:30" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#30"

/-- The heads `rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
