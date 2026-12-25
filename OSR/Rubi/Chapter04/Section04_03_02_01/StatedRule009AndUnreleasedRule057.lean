module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.3.2.1 (a+b tan)^m (c+d tan)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.3.2.1 #9 -/
def rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedForm : CalculusRule where
  id := "integration.rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedForm"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "e"), (.var "f"), (.var "b")])) (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))))
  independent := ["c", "d", "e", "f", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d"))) (.int 0),
    .ne (.fn "k" (.args [(.var "a"), (.var "e"), (.var "f"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 204745
  description := "RUBI 4.3.2.1 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:9" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#9"

/-- The heads `rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedForm.heads : List HeadSemantics := []

/-- RUBI 4.3.2.1 #57 -/
def rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion : CalculusRule where
  id := "integration.rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d"))) (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 2)))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 2)))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 2)))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 2)))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))))]
  independent := ["c", "d", "e", "f", "a", "b"]
  conditions := [.ne (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 2)) (.int 0)]
  priority := 204795
  description := "RUBI 4.3.2.1 #57"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:57" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#57"

/-- The heads `rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion.heads : List HeadSemantics := []

end

end OSR.Rubi
