module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.MultipleAngleSums
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules009To046AndUnreleasedRules045To046
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules048To050

@[expose] public section

/-!
# Rubi section 4.7.7: integrals with the expansion written out

RUBI's results for these rules only name `ExpandTrigToExp`.  Here the integral has the expansion itself:
each power of a trigonometric or hyperbolic function as a sum of exponentials, by the binomial theorem.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.7.7 #48, with the expansion written out -/
def rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected : CalculusRule := {rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated with
  id := "integration.rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.fn "v" (.args [(.var "x")]))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.fn "v" (.args [(.var "x")]))))), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.7.7 #48, with sin[v(x)]^n as sums of exponentials"}

/-- The heads `rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.binomialSum]

/-- RUBI 4.7.7 #49, with the expansion written out -/
def rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected : CalculusRule := {rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated with
  id := "integration.rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.fn "v" (.args [(.var "x")]))))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.fn "v" (.args [(.var "x")]))))), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.7.7 #49, with cos[v(x)]^n as sums of exponentials"}

/-- The heads `rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.binomialSum]

/-- RUBI 4.7.7 #50, with the expansion written out -/
def rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected : CalculusRule := {rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting with
  id := "integration.rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.fn "v" (.args [(.var "x")]))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.fn "v" (.args [(.var "x")]))))), (.var "m")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.fn "v" (.args [(.var "x")]))))), (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.fn "v" (.args [(.var "x")]))))), (.var "n")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.7.7 #50, with sin[v(x)]^m and cos[v(x)]^n as sums of exponentials"}

/-- The heads `rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.binomialSum]

/-- RUBI 4.7.7 #45, with the expansion written out -/
def rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewritingCorrected : CalculusRule := {rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting with
  id := "integration.rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "m"), (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))), (.var "n")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.7.7 #45, with sin[d + e x]^m cos[f + g x]^n as a sum over multiple angles"}

/-- The heads `rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

/-- RUBI 4.7.7 #46, with the expansion written out -/
def rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewritingCorrected : CalculusRule := {rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting with
  id := "integration.rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "m"), (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))), (.var "n")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.7.7 #46, with sin[d + e x]^m cos[f + g x]^n as a sum over multiple angles"}

/-- The heads `rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

/-- RUBI 4.7.7 #48, with the expansion written out -/
def rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles : CalculusRule := {rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated with
  id := "integration.rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles"
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.int 0), (.int 1), (.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.7.7 #48, with sin[v(x)]^n as a sum over multiple angles"}

/-- The heads `rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

/-- RUBI 4.7.7 #49, with the expansion written out -/
def rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles : CalculusRule := {rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated with
  id := "integration.rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles"
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.int 0), (.int 1), (.fn "v" (.args [(.var "x")])), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.7.7 #49, with cos[v(x)]^n as a sum over multiple angles"}

/-- The heads `rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

/-- RUBI 4.7.7 #50, with the expansion written out -/
def rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles : CalculusRule := {rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting with
  id := "integration.rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles"
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "m"), (.fn "v" (.args [(.var "x")])), (.var "n")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.7.7 #50, with sin[v(x)]^m cos[v(x)]^n as a sum over multiple angles"}

/-- The heads `rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

end OSR.Rubi
