module

public import OSR.Heads.Binomial
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules005To017AndVersion4_16Rules005To016
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules058To081AndUnreleasedRules070To072AndVersion4_16Rules001To004WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules030To069WithPowersOfLinear

@[expose] public section

/-!
# Rubi section 1.1.1.3: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.1.3 #3, with the expansion written out -/
def rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected : CalculusRule := {rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluated with
  id := "integration.rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args []))]
  description := "RUBI 1.1.1.3 #3, with (a + b x) (e + f x)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.3 #4, with the expansion written out -/
def rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected : CalculusRule := {rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluated with
  id := "integration.rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args []))]
  description := "RUBI 1.1.1.3 #4, with (a + b x) (e + f x)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.3 #5, with the expansion written out -/
def rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluatedCorrected : CalculusRule := {rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args []))]
  description := "RUBI 1.1.1.3 #5, with (a + b x) (e + f x)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.3 #3, with the expansion written out -/
def rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected : CalculusRule := {rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated with
  id := "integration.rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args []))]
  description := "RUBI 1.1.1.3 #3, with (a + b x) (e + f x)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.3 #4, with the expansion written out -/
def rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected : CalculusRule := {rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated with
  id := "integration.rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args []))]
  description := "RUBI 1.1.1.3 #4, with (a + b x) (e + f x)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.3 #5, with the expansion written out -/
def rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluatedCorrected : CalculusRule := {rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]) (.args []))]
  description := "RUBI 1.1.1.3 #5, with (a + b x) (e + f x)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.3 #60, with the expansion written out -/
def rubi01_01_01_03Rule060ThreeLinearPowersUnevaluatedCorrected : CalculusRule := {rubi01_01_01_03Rule060ThreeLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_03Rule060ThreeLinearPowersUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 1.1.1.3 #60, with (a + b x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi01_01_01_03Rule060ThreeLinearPowersUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule060ThreeLinearPowersUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.3 #52, with the expansion written out -/
def rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluatedCorrected : CalculusRule := {rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 1.1.1.3 #52, with (a + b x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.3 #12, with the expansion written out -/
def rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluatedCorrected : CalculusRule := {rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluated with
  id := "integration.rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  description := "RUBI 1.1.1.3 #12, with the partial fractions of 1/((a + b x) (c + d x)) for b c - a d ≠ 0"}

/-- The heads `rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluatedCorrected` uses, with their registered meanings. -/
def rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluatedCorrected.heads : List HeadSemantics := []

/-- RUBI 1.1.1.3 #11, with the expansion written out -/
def rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluatedCorrected : CalculusRule := {rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated with
  id := "integration.rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  description := "RUBI 1.1.1.3 #11, with the partial fractions of 1/((a + b x) (c + d x)) for b c - a d ≠ 0"}

/-- The heads `rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluatedCorrected` uses, with their registered meanings. -/
def rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluatedCorrected.heads : List HeadSemantics := []

end OSR.Rubi
