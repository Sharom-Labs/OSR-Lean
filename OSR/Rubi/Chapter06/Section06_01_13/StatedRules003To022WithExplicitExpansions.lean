module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter06.Section06_01_13.StatedRules003To022

@[expose] public section

/-!
# Rubi section 6.1.13: integrals with the expansion written out

RUBI's results for these rules only name `ExpandTrigReduce`.  Here the integral has the expansion itself:
a sum over multiple angles, over exponentials, or over binomial coefficients.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.1.13 #3, with the expansion written out -/
def rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluatedCorrected : CalculusRule := {rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluated with
  id := "integration.rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))), (.var "n")]))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 6.1.13 #3, with sinh[a + b x + c x^2]^n as sums of exponentials"}

/-- The heads `rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.1.13 #4, with the expansion written out -/
def rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluatedCorrected : CalculusRule := {rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluated with
  id := "integration.rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))), (.var "n")]))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 6.1.13 #4, with cosh[a + b x + c x^2]^n as sums of exponentials"}

/-- The heads `rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.1.13 #21, with the expansion written out -/
def rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluatedCorrected : CalculusRule := {rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated with
  id := "integration.rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 6.1.13 #21, with sinh[a + b x + c x^2]^n as sums of exponentials"}

/-- The heads `rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.1.13 #22, with the expansion written out -/
def rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluatedCorrected : CalculusRule := {rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated with
  id := "integration.rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 6.1.13 #22, with cosh[a + b x + c x^2]^n as sums of exponentials"}

/-- The heads `rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
