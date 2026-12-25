module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules037To044AndUnreleasedRules043To044
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules046To048

@[expose] public section

/-!
# Rubi section 6.7.7: integrals with the expansion written out

RUBI's results for these rules only name `ExpandTrigToExp`.  Here the integral has the expansion itself:
each power of a trigonometric or hyperbolic function as a sum of exponentials, by the binomial theorem.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.7.7 #46, with the expansion written out -/
def rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluatedCorrected : CalculusRule := {rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated with
  id := "integration.rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "v" (.args [(.var "x")])))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 6.7.7 #46, with sinh[v(x)]^n as sums of exponentials"}

/-- The heads `rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.7.7 #47, with the expansion written out -/
def rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluatedCorrected : CalculusRule := {rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated with
  id := "integration.rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "v" (.args [(.var "x")])))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 6.7.7 #47, with cosh[v(x)]^n as sums of exponentials"}

/-- The heads `rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.7.7 #48, with the expansion written out -/
def rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingCorrected : CalculusRule := {rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting with
  id := "integration.rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "v" (.args [(.var "x")])))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))), (.var "m")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.fn "v" (.args [(.var "x")])))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))), (.var "n")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 6.7.7 #48, with sinh[v(x)]^m and cosh[v(x)]^n as sums of exponentials"}

/-- The heads `rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.7.7 #43, with the expansion written out -/
def rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingCorrected : CalculusRule := {rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting with
  id := "integration.rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "m")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))))), (.var "n")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 6.7.7 #43, with sinh[d + e x]^m and cosh[f + g x]^n as sums of exponentials"}

/-- The heads `rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.7.7 #44, with the expansion written out -/
def rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingCorrected : CalculusRule := {rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting with
  id := "integration.rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "m")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))))), (.var "n")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 6.7.7 #44, with sinh[d + e x]^m and cosh[f + g x]^n as sums of exponentials"}

/-- The heads `rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
