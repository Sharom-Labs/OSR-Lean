module

public import OSR.HeadSemantics
public import OSR.Heads.MultipleAngleSums
public import OSR.Rubi.Chapter04.Section04_01_13.StatedRules005To024

@[expose] public section

/-!
# Rubi section 4.1.13: integrals with the expansion written out

RUBI's results for these rules only name `ExpandTrigReduce`.  Here the integral has the expansion itself:
a sum over multiple angles, over exponentials, or over binomial coefficients.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.13 #5, with the expansion written out -/
def rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected : CalculusRule := {rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated with
  id := "integration.rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.int 0), (.int 1), (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "n")]))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.1.13 #5, with sin[a + b x + c x^2]^n as a sum over multiple angles"}

/-- The heads `rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

/-- RUBI 4.1.13 #6, with the expansion written out -/
def rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluatedCorrected : CalculusRule := {rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluated with
  id := "integration.rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.int 0), (.int 1), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "n")]))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.1.13 #6, with cos[a + b x + c x^2]^n as a sum over multiple angles"}

/-- The heads `rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

/-- RUBI 4.1.13 #23, with the expansion written out -/
def rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluatedCorrected : CalculusRule := {rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluated with
  id := "integration.rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.int 0), (.int 1), (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.1.13 #23, with sin[a + b x + c x^2]^n as a sum over multiple angles"}

/-- The heads `rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

/-- RUBI 4.1.13 #24, with the expansion written out -/
def rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluatedCorrected : CalculusRule := {rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluated with
  id := "integration.rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.int 0), (.int 1), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.1.13 #24, with cos[a + b x + c x^2]^n as a sum over multiple angles"}

/-- The heads `rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

end OSR.Rubi
