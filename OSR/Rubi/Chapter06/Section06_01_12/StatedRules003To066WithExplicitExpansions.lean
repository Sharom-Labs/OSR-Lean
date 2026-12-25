module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules003To066

@[expose] public section

/-!
# Rubi section 6.1.12: integrals with the expansion written out

RUBI's results for these rules only name `ExpandTrigReduce`.  Here the integral has the expansion itself:
a sum over multiple angles, over exponentials, or over binomial coefficients.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.1.12 #3, with the expansion written out -/
def rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluatedCorrected : CalculusRule := {rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluated with
  id := "integration.rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))), (.var "p")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 6.1.12 #3, with (a + b sinh[c + d x^n])^p multiplied out by the binomial theorem"}

/-- The heads `rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.1.12 #4, with the expansion written out -/
def rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluatedCorrected : CalculusRule := {rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluated with
  id := "integration.rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))), (.var "p")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 6.1.12 #4, with (a + b cosh[c + d x^n])^p multiplied out by the binomial theorem"}

/-- The heads `rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.1.12 #11, with the expansion written out -/
def rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluatedCorrected : CalculusRule := {rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluated with
  id := "integration.rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))), (.var "p")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 6.1.12 #11, with (a + b sinh[c + d x^n])^p multiplied out by the binomial theorem"}

/-- The heads `rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.1.12 #12, with the expansion written out -/
def rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluatedCorrected : CalculusRule := {rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluated with
  id := "integration.rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))), (.var "p")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 6.1.12 #12, with (a + b cosh[c + d x^n])^p multiplied out by the binomial theorem"}

/-- The heads `rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.1.12 #43, with the expansion written out -/
def rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluatedCorrected : CalculusRule := {rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated with
  id := "integration.rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 6.1.12 #43, with (a + b sinh[c + d x^n])^p multiplied out by the binomial theorem"}

/-- The heads `rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.1.12 #44, with the expansion written out -/
def rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluatedCorrected : CalculusRule := {rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated with
  id := "integration.rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 6.1.12 #44, with (a + b cosh[c + d x^n])^p multiplied out by the binomial theorem"}

/-- The heads `rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.1.12 #65, with the expansion written out -/
def rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluatedCorrected : CalculusRule := {rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated with
  id := "integration.rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 6.1.12 #65, with (a + b sinh[c + d x^n])^p multiplied out by the binomial theorem"}

/-- The heads `rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.1.12 #66, with the expansion written out -/
def rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluatedCorrected : CalculusRule := {rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated with
  id := "integration.rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 6.1.12 #66, with (a + b cosh[c + d x^n])^p multiplied out by the binomial theorem"}

/-- The heads `rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
