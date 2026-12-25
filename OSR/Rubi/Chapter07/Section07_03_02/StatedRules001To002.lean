module

public import OSR.Heads.PolyLog
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.3.2 (d x)^m (a+b arctanh(c x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.3.1 #3 -/
def rubi07_03_02Rule001LinearInArctanhOverXClosedForm : CalculusRule where
  id := "integration.rubi07_03_02Rule001LinearInArctanhOverXClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))])))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))))
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutReal := [(.var "x")]
  offCutComplex := [(.var "x")]
  priority := 207289
  description := "RUBI 7.3.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:3" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#3"

/-- The heads `rubi07_03_02Rule001LinearInArctanhOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_03_02Rule001LinearInArctanhOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- `rubi07_03_02Rule001LinearInArctanhOverXClosedForm` for `a = 0`, where the result has no logarithm and no point need be left out over ℂ.
With `rubi07_03_02Rule001LinearInArctanhOverXClosedForm` this is the exact range: for `a ≠ 0` the result jumps by `2 π i a` on the cut (an argument
by hand, not proved in Lean). -/
def rubi07_03_02Rule001LinearInArctanhOverXClosedFormZeroConstantCase : CalculusRule where
  id := "integration.rubi07_03_02Rule001LinearInArctanhOverXClosedFormZeroConstantCase"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))])))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))))
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .eq (.var "a") (.int 0)]
  priority := 207289
  description := "RUBI 7.3.1 #3 for a = 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:3" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#3"

/-- The heads `rubi07_03_02Rule001LinearInArctanhOverXClosedFormZeroConstantCase` uses, with their registered meanings. -/
noncomputable def rubi07_03_02Rule001LinearInArctanhOverXClosedFormZeroConstantCase.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- RUBI 7.3.1 #4 -/
def rubi07_03_02Rule002LinearInArccothOverXClosedForm : CalculusRule where
  id := "integration.rubi07_03_02Rule002LinearInArccothOverXClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))]))))
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutReal := [(.var "x")]
  offCutComplex := [(.var "x")]
  priority := 207290
  description := "RUBI 7.3.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:4" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#4"

/-- The heads `rubi07_03_02Rule002LinearInArccothOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_03_02Rule002LinearInArccothOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.polyLog]

/-- `rubi07_03_02Rule002LinearInArccothOverXClosedForm` for `a = 0`, where the result has no logarithm and no point need be left out over ℂ.
With `rubi07_03_02Rule002LinearInArccothOverXClosedForm` this is the exact range: for `a ≠ 0` the result jumps by `2 π i a` on the cut (an argument
by hand, not proved in Lean). -/
def rubi07_03_02Rule002LinearInArccothOverXClosedFormZeroConstantCase : CalculusRule where
  id := "integration.rubi07_03_02Rule002LinearInArccothOverXClosedFormZeroConstantCase"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))]))))
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .eq (.var "a") (.int 0)]
  priority := 207290
  description := "RUBI 7.3.1 #4 for a = 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:4" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#4"

/-- The heads `rubi07_03_02Rule002LinearInArccothOverXClosedFormZeroConstantCase` uses, with their registered meanings. -/
noncomputable def rubi07_03_02Rule002LinearInArccothOverXClosedFormZeroConstantCase.heads : List HeadSemantics := [OSR.Heads.polyLog]

end

end OSR.Rubi
