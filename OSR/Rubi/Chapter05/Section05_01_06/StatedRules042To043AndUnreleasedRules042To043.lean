module

public import OSR.Heads.Derivative
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.1.6 Miscellaneous inverse sine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 5.1.6 #42 -/
def rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts : CalculusRule where
  id := "integration.rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:42"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")]))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 206113
  description := "Rubi 4.17.3.0 5.1.6 #42"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#42"

/-- The heads `rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- Rubi 4.17.3.0 5.1.6 #43 -/
def rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts : CalculusRule where
  id := "integration.rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:43"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")]))))) (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 206114
  description := "Rubi 4.17.3.0 5.1.6 #43"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#43"

/-- The heads `rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 5.1.6 #42 -/
def rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts : CalculusRule where
  id := "integration.rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:42"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")]))))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 206115
  description := "RUBI 5.1.6 #42"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:42" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#42"

/-- The heads `rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 5.1.6 #43 -/
def rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts : CalculusRule where
  id := "integration.rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:43"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")]))))) (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 206116
  description := "RUBI 5.1.6 #43"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:43" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#43"

/-- The heads `rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative]

end

end OSR.Rubi
