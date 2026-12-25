module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules086To087
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules057To063

@[expose] public section

/-!
# Rubi section 6.7.9: integrals with the expansion written out

RUBI's results for these rules only name `ExpandTrigReduce`.  Here the integral has the expansion itself:
a sum over multiple angles, over exponentials, or over binomial coefficients.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.7.9 #57, with the expansion written out -/
def rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluatedCorrected : CalculusRule := {rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluated with
  id := "integration.rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "v" (.args [(.var "x")])))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))), (.var "p")])) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "w" (.args [(.var "x")])))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "w" (.args [(.var "x")]))))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 6.7.9 #57, with sinh[v(x)]^p and sinh[w(x)]^q as sums of exponentials"}

/-- The heads `rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.7.9 #58, with the expansion written out -/
def rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluatedCorrected : CalculusRule := {rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluated with
  id := "integration.rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "v" (.args [(.var "x")])))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))), (.var "p")])) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "w" (.args [(.var "x")])))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "w" (.args [(.var "x")]))))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 6.7.9 #58, with cosh[v(x)]^p and cosh[w(x)]^q as sums of exponentials"}

/-- The heads `rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.7.9 #59, with the expansion written out -/
def rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingCorrected : CalculusRule := {rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting with
  id := "integration.rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "v" (.args [(.var "x")])))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))), (.var "p")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "w" (.args [(.var "x")])))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "w" (.args [(.var "x")]))))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 6.7.9 #59, with sinh[v(x)]^p and sinh[w(x)]^q as sums of exponentials"}

/-- The heads `rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.7.9 #60, with the expansion written out -/
def rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingCorrected : CalculusRule := {rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting with
  id := "integration.rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "v" (.args [(.var "x")])))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))), (.var "p")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "w" (.args [(.var "x")])))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "w" (.args [(.var "x")]))))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 6.7.9 #60, with cosh[v(x)]^p and cosh[w(x)]^q as sums of exponentials"}

/-- The heads `rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.7.9 #62, with the expansion written out -/
def rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluatedCorrected : CalculusRule := {rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluated with
  id := "integration.rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "v" (.args [(.var "x")])))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))), (.var "p")])) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "w" (.args [(.var "x")])))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "w" (.args [(.var "x")]))))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 6.7.9 #62, with sinh[v(x)]^p and cosh[w(x)]^q as sums of exponentials"}

/-- The heads `rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.7.9 #63, with the expansion written out -/
def rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingCorrected : CalculusRule := {rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting with
  id := "integration.rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "v" (.args [(.var "x")])))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))), (.var "p")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "w" (.args [(.var "x")])))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "w" (.args [(.var "x")]))))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 6.7.9 #63, with sinh[v(x)]^p and cosh[w(x)]^q as sums of exponentials"}

/-- The heads `rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.7.9 #86, with the expansion written out -/
def rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingCorrected : CalculusRule := {rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting with
  id := "integration.rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))), (.var "m")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))), (.var "n")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 6.7.9 #86, with sinh[a + b x]^m and sinh[c + d x]^n as sums of exponentials"}

/-- The heads `rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.7.9 #87, with the expansion written out -/
def rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingCorrected : CalculusRule := {rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting with
  id := "integration.rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))), (.var "m")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))), (.var "n")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 6.7.9 #87, with cosh[a + b x]^m and cosh[c + d x]^n as sums of exponentials"}

/-- The heads `rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
