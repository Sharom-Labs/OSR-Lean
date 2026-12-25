module

public import OSR.Heads.Comparison
public import OSR.Heads.Derivative
public import OSR.Heads.DomainConditions
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.1 Derivative integration rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.1 #7 -/
def rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.1 Derivative integration rules:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")])))])) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "a") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.var "a") (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")]))))]
  independent := ["a"]
  conditions := [.pred ⟨"osr1", "defined_near"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")])))]) (.args [])]
  priority := 208092
  description := "RUBI 9.1 #7"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.1 Derivative integration rules:7" "9 Miscellaneous/9.1 Derivative integration rules.m#7"

/-- The heads `rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.definedNear]

/-- RUBI 9.1 #8 -/
def rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.1 Derivative integration rules:8"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")])))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.var "b") (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")]))))]
  independent := ["p", "a", "b"]
  conditions := [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .or (.pred ⟨"osr1", "open_domain"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])) (.pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))), (.int 0)]) (.args []))]
  priority := 208093
  description := "RUBI 9.1 #8"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.1 Derivative integration rules:8" "9 Miscellaneous/9.1 Derivative integration rules.m#8"

/-- The heads `rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative, Heads.nowhereEqual, OSR.Heads.openDomain]

/-- RUBI 9.1 #4 -/
def rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm : CalculusRule where
  id := "integration.rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.1 Derivative integration rules:4"
  shape := .antideriv; x := "x"
  body := (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.fn "f" (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")]))))
  result := (.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")])))
  priority := 208094
  description := "RUBI 9.1 #4"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.1 Derivative integration rules:4" "9 Miscellaneous/9.1 Derivative integration rules.m#4"

/-- The heads `rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.1 #5 -/
def rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm : CalculusRule where
  id := "integration.rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.1 Derivative integration rules:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))) (.pow (.pow (.fn "g" (.args [(.var "x")])) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.fn "g" (.args [(.var "x")])) (.int (-1))))
  priority := 208095
  description := "RUBI 9.1 #5"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.1 Derivative integration rules:5" "9 Miscellaneous/9.1 Derivative integration rules.m#5"

/-- The heads `rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.1 #6 -/
def rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm : CalculusRule where
  id := "integration.rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.1 Derivative integration rules:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))) (.pow (.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")]))) (.int (-1))))
  result := (.app1 .ln (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.fn "g" (.args [(.var "x")])) (.int (-1)))))
  priority := 208096
  description := "RUBI 9.1 #6"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.1 Derivative integration rules:6" "9 Miscellaneous/9.1 Derivative integration rules.m#6"

/-- The heads `rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative]

end

end OSR.Rubi
