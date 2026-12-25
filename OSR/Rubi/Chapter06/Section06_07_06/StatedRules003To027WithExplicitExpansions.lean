module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter06.Section06_07_06.StatedRules003To027AndUnreleasedRules026To028

@[expose] public section

/-!
# Rubi section 6.7.6: integrals with the expansion written out

RUBI's results for these rules only name `ExpandTrigReduce`.  Here the integral has the expansion itself:
a sum over multiple angles, over exponentials, or over binomial coefficients.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.7.6 #3, with the expansion written out -/
def rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingCorrected : CalculusRule := {rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting with
  id := "integration.rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))), (.var "n")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))), (.var "p")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0),
    .int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 6.7.6 #3, with sinh[a + b x]^n and cosh[a + b x]^p as sums of exponentials"}

/-- The heads `rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.7.6 #25, with the expansion written out -/
def rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingCorrected : CalculusRule := {rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting with
  id := "integration.rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))), (.var "p")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 6.7.6 #25, with sinh[a + b x]^p and sinh[c + d x]^q as sums of exponentials"}

/-- The heads `rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.7.6 #26, with the expansion written out -/
def rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingCorrected : CalculusRule := {rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting with
  id := "integration.rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))), (.var "p")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 6.7.6 #26, with cosh[a + b x]^p and cosh[c + d x]^q as sums of exponentials"}

/-- The heads `rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.7.6 #27, with the expansion written out -/
def rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingCorrected : CalculusRule := {rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting with
  id := "integration.rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))), (.var "p")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 6.7.6 #27, with sinh[a + b x]^p and cosh[c + d x]^q as sums of exponentials"}

/-- The heads `rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
