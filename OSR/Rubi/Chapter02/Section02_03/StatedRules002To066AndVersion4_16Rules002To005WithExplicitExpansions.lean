module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To111AndUnreleasedRule090AndVersion4_16Rules001To061
public import OSR.Rubi.Chapter02.Section02_03.StatedRules002To107AndUnreleasedRule094AndVersion4_16Rules002To003
public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To106AndUnreleasedRule107AndVersion4_16Rules004To030

@[expose] public section

/-!
# Rubi section 2.3: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 2.3 #2, with the expansion written out -/
def rubi02_03Rule002PolynomialTimesExpUnevaluatedCorrected : CalculusRule := {rubi02_03Rule002PolynomialTimesExpUnevaluated with
  id := "integration.rubi02_03Rule002PolynomialTimesExpUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 2.3 #2, with Px(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi02_03Rule002PolynomialTimesExpUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule002PolynomialTimesExpUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 2.3 #3, with the expansion written out -/
def rubi02_03Rule003PolynomialTimesExpRewritingCorrected : CalculusRule := {rubi02_03Rule003PolynomialTimesExpRewriting with
  id := "integration.rubi02_03Rule003PolynomialTimesExpRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 2.3 #3, with Px(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi02_03Rule003PolynomialTimesExpRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule003PolynomialTimesExpRewritingCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 2.3 #5, with the expansion written out -/
def rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluatedCorrected : CalculusRule := {rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated with
  id := "integration.rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 2.3 #5, with Px(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 2.3 #6, with the expansion written out -/
def rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewritingCorrected : CalculusRule := {rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting with
  id := "integration.rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 2.3 #6, with Px(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewritingCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 2.3 #2, with the expansion written out -/
def rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluatedCorrected : CalculusRule := {rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated with
  id := "integration.rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 2.3 #2, with u(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 2.3 #3, with the expansion written out -/
def rubi02_03Version4_16Rule003PolynomialTimesExpRewritingCorrected : CalculusRule := {rubi02_03Version4_16Rule003PolynomialTimesExpRewriting with
  id := "integration.rubi02_03Version4_16Rule003PolynomialTimesExpRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 2.3 #3, with u(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi02_03Version4_16Rule003PolynomialTimesExpRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi02_03Version4_16Rule003PolynomialTimesExpRewritingCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 2.3 #4, with the expansion written out -/
def rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluatedCorrected : CalculusRule := {rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated with
  id := "integration.rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 2.3 #4, with w(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 2.3 #5, with the expansion written out -/
def rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewritingCorrected : CalculusRule := {rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting with
  id := "integration.rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 2.3 #5, with w(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewritingCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 2.3 #57, with the expansion written out -/
def rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluatedCorrected : CalculusRule := {rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluated with
  id := "integration.rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 2.3 #57, with (a + b F^(e (c + d x)))^p multiplied out by the binomial theorem"}

/-- The heads `rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 2.3 #66, with the expansion written out -/
def rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluatedCorrected : CalculusRule := {rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluated with
  id := "integration.rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 2.3 #66, with (a + b F^(e (c + d x)))^p multiplied out by the binomial theorem"}

/-- The heads `rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
