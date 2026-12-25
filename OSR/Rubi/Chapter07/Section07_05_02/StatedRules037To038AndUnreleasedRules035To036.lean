module

public import OSR.Heads.Derivative
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.5.2 Miscellaneous inverse hyperbolic secant: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 7.5.2 #37 -/
def rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts : CalculusRule where
  id := "integration.rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m:37"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := []
  priority := 207775
  description := "Rubi 4.17.3.0 7.5.2 #37"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#37"

/-- The heads `rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- Rubi 4.17.3.0 7.5.2 #38 -/
def rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts : CalculusRule where
  id := "integration.rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m:38"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := []
  priority := 207776
  description := "Rubi 4.17.3.0 7.5.2 #38"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#38"

/-- The heads `rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 7.5.2 #35 -/
def rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts : CalculusRule where
  id := "integration.rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:35"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := []
  priority := 207777
  description := "RUBI 7.5.2 #35"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:35" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#35"

/-- The heads `rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 7.5.2 #36 -/
def rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts : CalculusRule where
  id := "integration.rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:36"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := []
  priority := 207778
  description := "RUBI 7.5.2 #36"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:36" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#36"

/-- The heads `rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative]

end

end OSR.Rubi
