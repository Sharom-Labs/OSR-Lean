module

public import OSR.Heads.Derivative
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.5.2 Miscellaneous inverse secant: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 5.5.2 #23 -/
def rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts : CalculusRule where
  id := "integration.rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant.m:23"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  priority := 206590
  description := "Rubi 4.17.3.0 5.5.2 #23"
  provenance := releaseProvenance "5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant.m#23"

/-- The heads `rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- Rubi 4.17.3.0 5.5.2 #24 -/
def rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts : CalculusRule where
  id := "integration.rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant.m:24"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  priority := 206591
  description := "Rubi 4.17.3.0 5.5.2 #24"
  provenance := releaseProvenance "5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant.m#24"

/-- The heads `rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 5.5.2 #23 -/
def rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts : CalculusRule where
  id := "integration.rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:23"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  priority := 206592
  description := "RUBI 5.5.2 #23"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:23" "5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant.m#23"

/-- The heads `rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 5.5.2 #24 -/
def rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts : CalculusRule where
  id := "integration.rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:24"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  priority := 206593
  description := "RUBI 5.5.2 #24"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:24" "5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant.m#24"

/-- The heads `rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative]

end

end OSR.Rubi
