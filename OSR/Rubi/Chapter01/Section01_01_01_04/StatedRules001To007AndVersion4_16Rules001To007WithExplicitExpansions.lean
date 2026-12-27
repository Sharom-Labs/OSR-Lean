module

public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules038To050AndVersion4_16Rules001To007WithPowersOfLinear

@[expose] public section

/-!
# Rubi section 1.1.1.4: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.1.4 #1, with the expansion written out -/
def rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluatedCorrected : CalculusRule := {rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluated with
  id := "integration.rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args []))])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args []))]
  description := "RUBI 1.1.1.4 #1, with (a + b x)^m (e + f x) (g + h x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.4 #7, with the expansion written out -/
def rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluatedCorrected : CalculusRule := {rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluated with
  id := "integration.rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args []))])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0),
    .int (.var "p"),
    .ge (.var "p") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args []))]
  description := "RUBI 1.1.1.4 #7, with (c + d x)^n (e + f x)^p (g + h x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.4 #1, with the expansion written out -/
def rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluatedCorrected : CalculusRule := {rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluated with
  id := "integration.rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args []))])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args []))]
  description := "RUBI 1.1.1.4 #1, with (a + b x)^m (e + f x) (g + h x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.4 #7, with the expansion written out -/
def rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluatedCorrected : CalculusRule := {rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated with
  id := "integration.rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args []))])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0),
    .int (.var "p"),
    .ge (.var "p") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args []))]
  description := "RUBI 1.1.1.4 #7, with (c + d x)^n (e + f x)^p (g + h x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
