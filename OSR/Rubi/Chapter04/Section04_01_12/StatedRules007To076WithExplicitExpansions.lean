module

public import OSR.HeadSemantics
public import OSR.Heads.MultipleAngleSums
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules005To076

@[expose] public section

/-!
# Rubi section 4.1.12: integrals with the expansion written out

RUBI's results for these rules only name `ExpandTrigReduce`.  Here the integral has the expansion itself:
a sum over multiple angles, over exponentials, or over binomial coefficients.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.12 #7, with the expansion written out -/
def rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected : CalculusRule := {rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluated with
  id := "integration.rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.var "a"), (.var "b"), (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "p")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.12 #7, with (a + b sin[c + d (e + f x)^n])^p as a sum over multiple angles"}

/-- The heads `rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

/-- RUBI 4.1.12 #8, with the expansion written out -/
def rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected : CalculusRule := {rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluated with
  id := "integration.rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.var "a"), (.var "b"), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))), (.var "p")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.12 #8, with (a + b cos[c + d (e + f x)^n])^p as a sum over multiple angles"}

/-- The heads `rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

/-- RUBI 4.1.12 #17, with the expansion written out -/
def rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected : CalculusRule := {rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluated with
  id := "integration.rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.var "a"), (.var "b"), (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "p")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.12 #17, with (a + b sin[c + d (e + f x)^n])^p as a sum over multiple angles"}

/-- The heads `rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

/-- RUBI 4.1.12 #18, with the expansion written out -/
def rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected : CalculusRule := {rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluated with
  id := "integration.rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.var "a"), (.var "b"), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))), (.var "p")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.12 #18, with (a + b cos[c + d (e + f x)^n])^p as a sum over multiple angles"}

/-- The heads `rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

/-- RUBI 4.1.12 #53, with the expansion written out -/
def rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected : CalculusRule := {rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated with
  id := "integration.rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.var "a"), (.var "b"), (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.12 #53, with (a + b sin[c + d x^n])^p as a sum over multiple angles"}

/-- The heads `rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

/-- RUBI 4.1.12 #54, with the expansion written out -/
def rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected : CalculusRule := {rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated with
  id := "integration.rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.var "a"), (.var "b"), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.12 #54, with (a + b cos[c + d x^n])^p as a sum over multiple angles"}

/-- The heads `rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

/-- RUBI 4.1.12 #75, with the expansion written out -/
def rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected : CalculusRule := {rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated with
  id := "integration.rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.var "a"), (.var "b"), (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.12 #75, with (a + b sin[c + d x^n])^p as a sum over multiple angles"}

/-- The heads `rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

/-- RUBI 4.1.12 #76, with the expansion written out -/
def rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected : CalculusRule := {rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated with
  id := "integration.rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.var "a"), (.var "b"), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.12 #76, with (a + b cos[c + d x^n])^p as a sum over multiple angles"}

/-- The heads `rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

end OSR.Rubi
