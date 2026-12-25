module

public import OSR.HeadSemantics
public import OSR.Heads.MultipleAngleSums
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules003To104
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules055To061

@[expose] public section

/-!
# Rubi section 4.7.9: integrals with the expansion written out

RUBI's results for these rules only name `ExpandTrigReduce`.  Here the integral has the expansion itself:
a sum over multiple angles, over exponentials, or over binomial coefficients.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.7.9 #55, with the expansion written out -/
def rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluatedCorrected : CalculusRule := {rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluated with
  id := "integration.rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "p"), (.app2 .add (.fn "w" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "q")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 4.7.9 #55, with sin[v(x)]^p sin[w(x)]^q as a sum over multiple angles"}

/-- The heads `rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

/-- RUBI 4.7.9 #56, with the expansion written out -/
def rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluatedCorrected : CalculusRule := {rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluated with
  id := "integration.rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.fn "v" (.args [(.var "x")])), (.var "p"), (.fn "w" (.args [(.var "x")])), (.var "q")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 4.7.9 #56, with cos[v(x)]^p cos[w(x)]^q as a sum over multiple angles"}

/-- The heads `rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

/-- RUBI 4.7.9 #57, with the expansion written out -/
def rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewritingCorrected : CalculusRule := {rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewriting with
  id := "integration.rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "p"), (.app2 .add (.fn "w" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 4.7.9 #57, with sin[v(x)]^p sin[w(x)]^q as a sum over multiple angles"}

/-- The heads `rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

/-- RUBI 4.7.9 #58, with the expansion written out -/
def rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewritingCorrected : CalculusRule := {rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewriting with
  id := "integration.rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.fn "v" (.args [(.var "x")])), (.var "p"), (.fn "w" (.args [(.var "x")])), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 4.7.9 #58, with cos[v(x)]^p cos[w(x)]^q as a sum over multiple angles"}

/-- The heads `rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

/-- RUBI 4.7.9 #60, with the expansion written out -/
def rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected : CalculusRule := {rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluated with
  id := "integration.rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "p"), (.fn "w" (.args [(.var "x")])), (.var "q")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 4.7.9 #60, with sin[v(x)]^p cos[w(x)]^q as a sum over multiple angles"}

/-- The heads `rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

/-- RUBI 4.7.9 #61, with the expansion written out -/
def rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected : CalculusRule := {rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting with
  id := "integration.rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "p"), (.fn "w" (.args [(.var "x")])), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 4.7.9 #61, with sin[v(x)]^p cos[w(x)]^q as a sum over multiple angles"}

/-- The heads `rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

/-- RUBI 4.7.9 #94, with the expansion written out -/
def rubi04_07_09Rule094FunctionTimesTwoSinPowersRewritingCorrected : CalculusRule := {rubi04_07_09Rule094FunctionTimesTwoSinPowersRewriting with
  id := "integration.rubi04_07_09Rule094FunctionTimesTwoSinPowersRewritingCorrected"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "m"), (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "n")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.7.9 #94, with sin[a + b x]^m sin[c + d x]^n as a sum over multiple angles"}

/-- The heads `rubi04_07_09Rule094FunctionTimesTwoSinPowersRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule094FunctionTimesTwoSinPowersRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

/-- RUBI 4.7.9 #95, with the expansion written out -/
def rubi04_07_09Rule095FunctionTimesTwoCosPowersRewritingCorrected : CalculusRule := {rubi04_07_09Rule095FunctionTimesTwoCosPowersRewriting with
  id := "integration.rubi04_07_09Rule095FunctionTimesTwoCosPowersRewritingCorrected"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))), (.var "m"), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))), (.var "n")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.7.9 #95, with cos[a + b x]^m cos[c + d x]^n as a sum over multiple angles"}

/-- The heads `rubi04_07_09Rule095FunctionTimesTwoCosPowersRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule095FunctionTimesTwoCosPowersRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

end OSR.Rubi
