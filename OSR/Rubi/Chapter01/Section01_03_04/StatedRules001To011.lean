module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.3.4 P(x) Q(x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #1 -/
def rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "h") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "g"))) (.pow (.var "h") (.int (-1))))])) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]
  independent := ["g", "h", "m", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203118
  description := "RUBI 1.3.4 #1"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:1" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#1"

/-- The heads `rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.3.4 #2 -/
def rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1))))])) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["u0", "u1", "m", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .ne (.var "u0") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203119
  description := "RUBI 1.3.4 #2"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:2" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#2"

/-- The heads `rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.3.4 #3 -/
def rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "h") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "g"))) (.pow (.var "h") (.int (-1))))])) (.var "p"))) (.pow (.fn "Qn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "g"))) (.pow (.var "h") (.int (-1))))])) (.var "q"))))]
  substs := [("I1", (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]
  independent := ["g", "h", "m", "p", "q"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203120
  description := "RUBI 1.3.4 #3"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:3" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#3"

/-- The heads `rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialDegree]

/-- RUBI 1.3.4 #4 -/
def rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1))))])) (.var "p"))) (.pow (.fn "Qn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1))))])) (.var "q"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["u0", "u1", "m", "p", "q"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "u0") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203121
  description := "RUBI 1.3.4 #4"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:4" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#4"

/-- The heads `rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialDegree]

/-- RUBI 1.3.4 #5 -/
def rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "q"))) (.pow (.fn "Rn" (.args [(.var "x")])) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "h") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "g"))) (.pow (.var "h") (.int (-1))))])) (.var "p"))) (.pow (.fn "Qn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "g"))) (.pow (.var "h") (.int (-1))))])) (.var "q"))) (.pow (.fn "Rn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "g"))) (.pow (.var "h") (.int (-1))))])) (.var "r"))))]
  substs := [("I1", (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]
  independent := ["g", "h", "m", "p", "q", "r"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Rn" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Rn" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 203122
  description := "RUBI 1.3.4 #5"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:5" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#5"

/-- The heads `rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialDegree]

/-- RUBI 1.3.4 #6 -/
def rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "q"))) (.pow (.fn "Rn" (.args [(.var "x")])) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1))))])) (.var "p"))) (.pow (.fn "Qn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1))))])) (.var "q"))) (.pow (.fn "Rn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1))))])) (.var "r"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["u0", "u1", "m", "p", "q", "r"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Rn" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Rn" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "u0") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 203123
  description := "RUBI 1.3.4 #6"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:6" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#6"

/-- The heads `rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialDegree]

/-- RUBI 1.3.4 #9 -/
def rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "h") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "g"))) (.pow (.var "h") (.int (-1))))])) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]
  independent := ["g", "h", "m", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203124
  description := "RUBI 1.3.4 #9"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:9" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#9"

/-- The heads `rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.3.4 #10 -/
def rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1))))])) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["u0", "u1", "m", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .ne (.var "u0") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203125
  description := "RUBI 1.3.4 #10"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:10" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#10"

/-- The heads `rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.3.4 #11 -/
def rubi01_03_04Rule011SqrtOfPolynomialInXSquaredOverQuarticBinomialSubstitution : CalculusRule where
  id := "integration.rubi01_03_04Rule011SqrtOfPolynomialInXSquaredOverQuarticBinomialSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:11"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.fn "v" (.args [(.pow (.var "x") (.int 2))])) (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])))) (.pow (.var "x") (.int 4)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.fn "v" (.args [(.pow (.var "x") (.int 2))])) (.int 2)) (.int (-1)))))]
  independent := ["d", "e"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.int 0),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .eq (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "e"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203126
  description := "RUBI 1.3.4 #11"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:11" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#11"

/-- The heads `rubi01_03_04Rule011SqrtOfPolynomialInXSquaredOverQuarticBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Rule011SqrtOfPolynomialInXSquaredOverQuarticBinomialSubstitution.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

end

end OSR.Rubi
