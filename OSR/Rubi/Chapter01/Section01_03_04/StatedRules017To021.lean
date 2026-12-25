module

public import OSR.Heads.Derivative
public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.3.4 P(x) Q(x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #17 -/
def rubi01_03_04Rule017PolynomialOverPolynomialReduction : CalculusRule where
  id := "integration.rubi01_03_04Rule017PolynomialOverPolynomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pm" (.args [(.var "x")])) (.pow (.fn "Qn" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.app1 .ln (.fn "Qn" (.args [(.var "x")])))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.app2 .mul (.app2 .add (.fn "Pm" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.fn "Qn" (.args [(.var "x")])) (.int (-1)))))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "constant"⟩ "x" (.args [(.app2 .add (.fn "Pm" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))))]) (.args []),
    .ne (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .defined (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))]
  offCutComplex := [(.fn "Qn" (.args [(.var "x")]))]
  priority := 203132
  description := "RUBI 1.3.4 #17"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:17" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#17"

/-- The heads `rubi01_03_04Rule017PolynomialOverPolynomialReduction` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Rule017PolynomialOverPolynomialReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.constant, OSR.Heads.derivative]

/-- RUBI 1.3.4 #18 -/
def rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction : CalculusRule where
  id := "integration.rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pm" (.args [(.var "x")])) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.pow (.fn "Qn" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.app2 .add (.var "p") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.app2 .mul (.app2 .add (.fn "Pm" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.pow (.fn "Qn" (.args [(.var "x")])) (.var "p")))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "constant"⟩ "x" (.args [(.app2 .add (.fn "Pm" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))))]) (.args []),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .defined (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))]
  priority := 203133
  description := "RUBI 1.3.4 #18"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:18" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#18"

/-- The heads `rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.constant, OSR.Heads.derivative]

/-- RUBI 1.3.4 #19 -/
def rubi01_03_04Rule019PolynomialOverPolynomialReduction : CalculusRule where
  id := "integration.rubi01_03_04Rule019PolynomialOverPolynomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pm" (.args [(.var "x")])) (.pow (.fn "Qn" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.app1 .ln (.fn "Qn" (.args [(.var "x")])))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.fn "Pm" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")])))) (.pow (.fn "Qn" (.args [(.var "x")])) (.int (-1)))))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .ne (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .defined (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))]
  offCutComplex := [(.fn "Qn" (.args [(.var "x")]))]
  priority := 203134
  description := "RUBI 1.3.4 #19"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:19" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#19"

/-- The heads `rubi01_03_04Rule019PolynomialOverPolynomialReduction` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Rule019PolynomialOverPolynomialReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.derivative]

/-- RUBI 1.3.4 #20 -/
def rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction : CalculusRule where
  id := "integration.rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pm" (.args [(.var "x")])) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.pow (.fn "Qn" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.app2 .add (.var "p") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.fn "Pm" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")])))) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .defined (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))]
  priority := 203135
  description := "RUBI 1.3.4 #20"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:20" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#20"

/-- The heads `rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.derivative]

/-- RUBI 1.3.4 #21 -/
def rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction : CalculusRule where
  id := "integration.rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pm" (.args [(.var "x")])) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.pow (.var "x") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])))) (.int 1)))) (.pow (.fn "Qn" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.var "p"))) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.var "p"))) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.var "p"))) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.fn "Pm" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.pow (.var "x") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])))))) (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])))) (.int 1)) (.fn "Qn" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.var "x")) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")])))))) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.var "p"))) (.int 1)) (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .defined (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))]
  excluded := [(.var "x")]
  priority := 203136
  description := "RUBI 1.3.4 #21"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:21" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#21"

/-- The heads `rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.derivative]

end

end OSR.Rubi
