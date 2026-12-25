module

public import OSR.Heads.Comparison
public import OSR.Heads.Derivative
public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.4.1 Algebraic function simplification: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.4.1 #68 -/
def rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))))]
  independent := ["a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203140
  description := "RUBI 1.4.1 #68"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:68" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#68"

/-- The heads `rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #69 -/
def rubi01_04_01Rule007FunctionTimesLinearPowerRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule007FunctionTimesLinearPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .int (.var "p"),
    .ne (.var "p") (.int 0)]
  priority := 203141
  description := "RUBI 1.4.1 #69"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:69" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#69"

/-- The heads `rubi01_04_01Rule007FunctionTimesLinearPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule007FunctionTimesLinearPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #70 -/
def rubi01_04_01Rule008FunctionTimesLinearPowerRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule008FunctionTimesLinearPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:70"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.var "p")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 203142
  description := "RUBI 1.4.1 #70"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:70" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#70"

/-- The heads `rubi01_04_01Rule008FunctionTimesLinearPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule008FunctionTimesLinearPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.1.7 #1 -/
def rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.fn "Px" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))]))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  priority := 203151
  description := "RUBI 1.1.1.7 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:1" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#1"

/-- The heads `rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient]

/-- RUBI 1.1.1.7 #23 -/
def rubi01_04_01Rule024PolynomialOverPolynomialClosedForm : CalculusRule where
  id := "integration.rubi01_04_01Rule024PolynomialOverPolynomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:23"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.fn "Pp" (.args [(.var "x")])) (.pow (.fn "Qq" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args []))])) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args []))]))])) (.fn "Qq" (.args [(.var "x")]))))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [])) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))),
    .pred ⟨"osr1", "identity"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")])), (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args []))])) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [(.var "x")])))]) (.args []),
    .ne (.fn "k" (.args [(.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args []))]))])) (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 203154
  description := "RUBI 1.1.1.7 #23"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:23" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#23"

/-- The heads `rubi01_04_01Rule024PolynomialOverPolynomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.identicallyEqual, OSR.Heads.derivative]

/-- RUBI 1.1.1.7 #24 -/
def rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm : CalculusRule where
  id := "integration.rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.fn "Pp" (.args [(.var "x")])) (.pow (.fn "Qq" (.args [(.var "x")])) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args []))])) (.pow (.var "x") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])))) (.int 1)))) (.pow (.fn "Qq" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])))) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))
  independent := ["m"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])))) (.int 1)) (.int 0),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])))) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args []))]))) (.fn "Pp" (.args [(.var "x")]))), (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args []))])) (.pow (.var "x") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])))))) (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])))) (.int 1)) (.fn "Qq" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.var "x")) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [(.var "x")])))))]) (.args []),
    .ne (.var "m") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 203155
  description := "RUBI 1.1.1.7 #24"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:24" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#24"

/-- The heads `rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.derivative, OSR.Heads.agree]

/-- RUBI 1.1.1.7 #25 -/
def rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm : CalculusRule where
  id := "integration.rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Pp" (.args [(.var "x")])) (.pow (.fn "Qq" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "Rr" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args []))])) (.pow (.var "x") (.app2 .add (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])))) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Rr" (.args [(.var "x")]))]) (.args [])))) (.int 1)))) (.pow (.fn "Qq" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.fn "Rr" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])))) (.app2 .mul (.var "n") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Rr" (.args [(.var "x")]))]) (.args [])))) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Rr" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Rr" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))
  independent := ["m", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Rr" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int (-1)),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .add (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])))) (.app2 .mul (.var "n") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Rr" (.args [(.var "x")]))]) (.args [])))) (.int 1)) (.int 0),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])))) (.app2 .mul (.var "n") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Rr" (.args [(.var "x")]))]) (.args [])))) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Rr" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Rr" (.args [(.var "x")]))]) (.args []))]))) (.fn "Pp" (.args [(.var "x")]))), (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args []))])) (.pow (.var "x") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])))) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Rr" (.args [(.var "x")]))]) (.args [])))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])))) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Rr" (.args [(.var "x")]))]) (.args [])))) (.int 1)) (.fn "Qq" (.args [(.var "x")]))) (.fn "Rr" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.var "x")) (.fn "Rr" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [(.var "x")])))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.var "x")) (.fn "Qq" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Rr" (.args [(.var "x")]))]) (.args [(.var "x")])))))]) (.args []),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 203157
  description := "RUBI 1.1.1.7 #25"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:25" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#25"

/-- The heads `rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.derivative, OSR.Heads.agree]

/-- RUBI 1.4.1 #86 -/
def rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:86"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.pow (.var "x") (.var "r")) (.fn "Px" (.args [(.var "x")]))) (.var "p")) (.fn "Fx" (.args [(.var "x")])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))))]
  independent := ["r", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .int (.var "r"),
    .gt (.var "r") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203160
  description := "RUBI 1.4.1 #86"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:86" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#86"

/-- The heads `rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.4.1 #95 -/
def rubi01_04_01Rule041XPowerTimesFunctionSubstitution : CalculusRule where
  id := "integration.rubi01_04_01Rule041XPowerTimesFunctionSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:95"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Fx" (.args [(.var "x")])))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.fn "Fx" (.args [(.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])))]))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))))]
  independent := ["m"]
  conditions := [.rat (.var "m"),
    .nint (.var "m")]
  priority := 203169
  description := "RUBI 1.4.1 #95"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:95" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#95"

/-- The heads `rubi01_04_01Rule041XPowerTimesFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule041XPowerTimesFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 1.4.1 #108 -/
def rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution : CalculusRule where
  id := "integration.rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:108"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "r")) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .mul (.var "c") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.int 1))) (.int (-1)))) (.pow (.fn "u" (.args [(.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .mul (.var "c") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .mul (.int (-1)) (.pow (.var "n") (.int (-1))))))])) (.var "r"))))]
  substs := [("I1", (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))))]
  independent := ["r", "e", "a", "b", "n", "c", "d", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .rat (.var "p"),
    .nint (.var "p"),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .int (.var "r"),
    .ne (.var "r") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203189
  description := "RUBI 1.4.1 #108"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:108" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#108"

/-- The heads `rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.denominator]

/-- RUBI 1.4.1 #108 where `b c - a d` is not `0`. -/
def rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:108"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "r")) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .mul (.var "c") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.int 1))) (.int (-1)))) (.pow (.fn "u" (.args [(.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .mul (.var "c") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .mul (.int (-1)) (.pow (.var "n") (.int (-1))))))])) (.var "r"))))]
  substs := [("I1", (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))))]
  independent := ["r", "e", "a", "b", "n", "c", "d", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .rat (.var "p"),
    .nint (.var "p"),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .int (.var "r"),
    .ne (.var "r") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 203189
  description := "RUBI 1.4.1 #108"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:108" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#108"

/-- The heads `rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.denominator]

/-- RUBI 1.4.1 #109 -/
def rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution : CalculusRule where
  id := "integration.rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:109"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "r"))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .mul (.var "c") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 1))) (.int (-1)))) (.pow (.fn "u" (.args [(.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .mul (.var "c") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .mul (.int (-1)) (.pow (.var "n") (.int (-1))))))])) (.var "r"))))]
  substs := [("I1", (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))))]
  independent := ["m", "r", "e", "a", "b", "n", "c", "d", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .rat (.var "p"),
    .nint (.var "p"),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .int (.var "m"),
    .int (.var "r"),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203190
  description := "RUBI 1.4.1 #109"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:109" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#109"

/-- The heads `rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.denominator]

/-- RUBI 1.4.1 #109 where `b c - a d` is not `0`. -/
def rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:109"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "r"))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .mul (.var "c") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 1))) (.int (-1)))) (.pow (.fn "u" (.args [(.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .mul (.var "c") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .mul (.int (-1)) (.pow (.var "n") (.int (-1))))))])) (.var "r"))))]
  substs := [("I1", (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))))]
  independent := ["m", "r", "e", "a", "b", "n", "c", "d", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .rat (.var "p"),
    .nint (.var "p"),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .int (.var "m"),
    .int (.var "r"),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 203190
  description := "RUBI 1.4.1 #109"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:109" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#109"

/-- The heads `rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.denominator]

/-- RUBI 1.4.1 #121 -/
def rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:121"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "n"))))]
  independent := ["a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203203
  description := "RUBI 1.4.1 #121"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:121" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#121"

/-- The heads `rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #122 -/
def rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:122"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "n")) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .int (.var "p"),
    .ne (.var "p") (.int 0)]
  priority := 203204
  description := "RUBI 1.4.1 #122"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:122" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#122"

/-- The heads `rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #123 -/
def rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:123"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "n")) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "n")) (.var "p")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]
  priority := 203205
  description := "RUBI 1.4.1 #123"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:123" "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#123"

/-- The heads `rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule080FunctionTimesQuadraticBinomialPowerRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
