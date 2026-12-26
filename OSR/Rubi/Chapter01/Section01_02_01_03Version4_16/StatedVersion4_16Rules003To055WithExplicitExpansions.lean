module

public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules027To054OfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules055To082WithPowersOfLinear

@[expose] public section

/-!
# Rubi section 1.2.1.3: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.1.3 #4, with the expansion written out -/
def rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args []))]
  description := "RUBI 1.2.1.3 #4, with (f + g x) (a + c x^2)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.1.3 #10, with the expansion written out -/
def rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args []))]
  description := "RUBI 1.2.1.3 #10, with (f + g x) (a + c x^2)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.1.3 #3, with the expansion written out -/
def rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args []))]
  description := "RUBI 1.2.1.3 #3, with (f + g x) (a + b x + c x^2)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.1.3 #9, with the expansion written out -/
def rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args []))]
  description := "RUBI 1.2.1.3 #9, with (f + g x) (a + b x + c x^2)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.1.3 #54, with the expansion written out -/
def rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingCorrected : CalculusRule := {rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]) (.args []))])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]) (.args []))]
  description := "RUBI 1.2.1.3 #54, with (d + e x)^m (f + g x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.1.3 #55, with the expansion written out -/
def rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingCorrected : CalculusRule := {rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]) (.args []))])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]) (.args []))]
  description := "RUBI 1.2.1.3 #55, with (d + e x)^m (f + g x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
