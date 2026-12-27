module

public import OSR.Heads.Binomial
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules007To074AndVersion4_16Rules065To116
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules044To076WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules004To026WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules027To058WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules059To083WithPowersOfLinear

@[expose] public section

/-!
# Rubi section 1.2.1.2: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.1.2 #74, with the expansion written out -/
def rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedCorrected : CalculusRule := {rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated with
  id := "integration.rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedCorrected"
  integrals := [("I1", .app2 .add (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")])) (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 1.2.1.2 #74, with the quotient of (d + e x)^m by a + b x + c x^2, plus the remainder divided by a + b x + c x^2"}

/-- The heads `rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.2.1.2 #75, with the expansion written out -/
def rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedCorrected : CalculusRule := {rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated with
  id := "integration.rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedCorrected"
  integrals := [("I1", .app2 .add (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")])) (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 1.2.1.2 #75, with the quotient of (d + e x)^m by a + c x^2, plus the remainder divided by a + c x^2"}

/-- The heads `rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.2.1.2 #11, with the expansion written out -/
def rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.1.2 #11, with (a + b x + c x^2)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.1.2 #44, with the expansion written out -/
def rubi01_02_01_02Rule044LinearPowerTimesQuadraticPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_01_02Rule044LinearPowerTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_02Rule044LinearPowerTimesQuadraticPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.1.2 #44, with (a + b x + c x^2)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_02Rule044LinearPowerTimesQuadraticPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Rule044LinearPowerTimesQuadraticPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.1.2 #56, with the expansion written out -/
def rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.1.2 #56, with (a + b x + c x^2)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.1.2 #70, with the expansion written out -/
def rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "p"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.var "k")))]) (.args [(.int 0), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.1.2 #70, with (a + c x^2)^p multiplied out by the binomial theorem"}

/-- The heads `rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 1.2.1.2 #47, with the expansion written out -/
def rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluatedCorrected : CalculusRule := {rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluated with
  id := "integration.rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluatedCorrected"
  integrals := [("I1", .app2 .add (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")])) (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 1.2.1.2 #47, with the quotient of (d + e x)^m by a + b x + c x^2, plus the remainder divided by a + b x + c x^2"}

/-- The heads `rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.2.1.2 #6, with the expansion written out -/
def rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluatedCorrected"
  integrals := [("I1", .bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args []))]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]) (.args []))]
  description := "RUBI 1.2.1.2 #6, with (d + e x) (a + b x + c x^2)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.1.2 #71, with the expansion written out -/
def rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.1.2 #71, with (a + b x + c x^2)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
