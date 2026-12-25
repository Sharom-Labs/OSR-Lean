module

public import OSR.Heads.Comparison
public import OSR.Heads.Derivative
public import OSR.Heads.PolyLog
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.8 Polylogarithm function: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.8 #25 -/
def rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm : CalculusRule where
  id := "integration.rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.fn "v" (.args [(.var "x")]))])))
  result := (.app2 .mul (.var "q") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.fn "v" (.args [(.var "x")]))])))
  independent := ["q", "n"]
  conditions := [.ne (.var "q") (.int 0)]
  priority := 208040
  description := "RUBI 8.8 #25"
  provenance := migratedListProvenance "rubi:8 Special functions/8.8 Polylogarithm function:25" "8 Special functions/8.8 Polylogarithm function.m#25"

/-- The heads `rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm.heads : List HeadSemantics := [OSR.Heads.polyLog, OSR.Heads.derivative]

/-- RUBI 8.8 #26 -/
def rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction : CalculusRule where
  id := "integration.rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.fn "v" (.args [(.var "x")]))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "q") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.fn "v" (.args [(.var "x")]))]))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.fn "v" (.args [(.var "x")]))]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["q", "n"]
  conditions := [.ne (.var "q") (.int 0),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [])]
  priority := 208041
  description := "RUBI 8.8 #26"
  provenance := migratedListProvenance "rubi:8 Special functions/8.8 Polylogarithm function:26" "8 Special functions/8.8 Polylogarithm function.m#26"

/-- The heads `rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.heads : List HeadSemantics := [OSR.Heads.polyLog, OSR.Heads.derivative, OSR.Heads.differentiable]

end

end OSR.Rubi
