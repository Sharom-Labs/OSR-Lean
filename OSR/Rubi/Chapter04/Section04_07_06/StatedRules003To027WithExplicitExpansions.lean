module

public import OSR.HeadSemantics
public import OSR.Heads.MultipleAngleSums
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules003To027AndUnreleasedRules026To028

@[expose] public section

/-!
# Rubi section 4.7.6: integrals with the expansion written out

RUBI's results for these rules only name `ExpandTrigReduce`.  Here the integral has the expansion itself:
a sum over multiple angles, over exponentials, or over binomial coefficients.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.7.6 #3, with the expansion written out -/
def rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected : CalculusRule := {rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting with
  id := "integration.rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))), (.var "p")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0),
    .int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.7.6 #3, with sin[a + b x]^n cos[a + b x]^p as a sum over multiple angles"}

/-- The heads `rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

/-- RUBI 4.7.6 #25, with the expansion written out -/
def rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewritingCorrected : CalculusRule := {rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting with
  id := "integration.rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "p"), (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 4.7.6 #25, with sin[a + b x]^p sin[c + d x]^q as a sum over multiple angles"}

/-- The heads `rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

/-- RUBI 4.7.6 #26, with the expansion written out -/
def rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewritingCorrected : CalculusRule := {rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting with
  id := "integration.rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))), (.var "p"), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 4.7.6 #26, with cos[a + b x]^p cos[c + d x]^q as a sum over multiple angles"}

/-- The heads `rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

/-- RUBI 4.7.6 #27, with the expansion written out -/
def rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected : CalculusRule := {rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting with
  id := "integration.rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "p"), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 4.7.6 #27, with sin[a + b x]^p cos[c + d x]^q as a sum over multiple angles"}

/-- The heads `rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum]

end OSR.Rubi
