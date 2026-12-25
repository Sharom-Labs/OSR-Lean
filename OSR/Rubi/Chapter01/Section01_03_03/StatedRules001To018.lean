module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.3.3 P(x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #34 -/
def rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))))]
  independent := ["c", "m", "u0", "u1", "un", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203097
  description := "RUBI 1.3.4 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:34" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#34"

/-- The heads `rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.3.4 #50 -/
def rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p"))))]
  independent := ["u0", "u1", "un", "u2", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203100
  description := "RUBI 1.3.4 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:50" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#50"

/-- The heads `rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.3.4 #51 -/
def rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p"))))]
  independent := ["d", "m", "u0", "u1", "un", "u2", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203101
  description := "RUBI 1.3.4 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:51" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#51"

/-- The heads `rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.3.3 #6 -/
def rubi01_03_03Rule008PolynomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_03_03Rule008PolynomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.fn "Pn" (.args [(.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1)))])) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))))])) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "x") (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1)))])) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .defined (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1)))])) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))]
  priority := 203104
  description := "RUBI 1.3.3 #6"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:6" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#6"

/-- The heads `rubi01_03_03Rule008PolynomialPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule008PolynomialPowerSubstitution.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.3.3 #9 -/
def rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluated : CalculusRule where
  id := "integration.rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.var "p"))))]
  independent := ["p"]
  conditions := [.gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [])) (.int 2),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]
  priority := 203107
  description := "RUBI 1.3.3 #9"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:9" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#9"

/-- The heads `rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialDegree]

/-- RUBI 1.3.3 #11 -/
def rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .int (.var "p"),
    .gt (.int 0) (.var "p")]
  priority := 203109
  description := "RUBI 1.3.3 #11"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:11" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#11"

/-- The heads `rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialDegree]

/-- RUBI 1.3.3 #12 -/
def rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .int (.var "p"),
    .gt (.var "p") (.int 1)]
  priority := 203110
  description := "RUBI 1.3.3 #12"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:12" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#12"

/-- The heads `rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialDegree]

/-- RUBI 1.3.3 #13 -/
def rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 203111
  description := "RUBI 1.3.3 #13"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:13" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#13"

/-- The heads `rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialDegree]

end

end OSR.Rubi
