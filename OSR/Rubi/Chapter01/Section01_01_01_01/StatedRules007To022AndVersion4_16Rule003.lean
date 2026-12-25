module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.1.1 (a+b x)^m: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.1 #6 -/
def rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")])))) (.fn "w" (.args [(.var "x")]))) (.fn "p" (.args [(.var "x")]))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.fn "v" (.args [(.var "x")]))) (.fn "w" (.args [(.var "x")]))) (.fn "p" (.args [(.var "x")])))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200005
  description := "RUBI 9.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:6" "9 Miscellaneous/9.1 Integrand simplification rules.m#6"

/-- The heads `rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 9.1 #7 -/
def rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .rat (.var "p"),
    .ne (.var "p") (.int 0)]
  priority := 200006
  description := "RUBI 9.1 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:7" "9 Miscellaneous/9.1 Integrand simplification rules.m#7"

/-- The heads `rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Rubi 4.17.3.0 1.1.1.1 #10 -/
def rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.pow (.var "x") (.var "r")) (.fn "Px" (.args [(.var "x")]))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.app2 .mul (.var "p") (.var "r"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "r"))))) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))))]
  independent := ["e", "m", "r", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .int (.var "r"),
    .gt (.var "r") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200008
  description := "Rubi 4.17.3.0 1.1.1.1 #10"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#10"

/-- The heads `rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Rubi 4.17.3.0 1.1.1.1 #22 -/
def rubi01_01_01_01Rule022OneOverLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_01Rule022OneOverLinearClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:22"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.var "c") (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.var "b") (.int (-1))))
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "k" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200015
  description := "Rubi 4.17.3.0 1.1.1.1 #22"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#22"

/-- The heads `rubi01_01_01_01Rule022OneOverLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_01Rule022OneOverLinearClosedForm.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #3 -/
def rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "b") (.int (-1))))
  independent := ["a", "b"]
  conditions := [.ne (.fn "k" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200036
  description := "RUBI 1.1.1.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:3" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#3"

/-- The heads `rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm.heads : List HeadSemantics := []

end

end OSR.Rubi
