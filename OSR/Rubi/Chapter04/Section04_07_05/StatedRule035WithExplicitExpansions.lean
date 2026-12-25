module

public import OSR.HeadSemantics
public import OSR.Heads.MultipleAngleSums
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules012To083AndUnreleasedRule072

@[expose] public section

/-!
# Rubi section 4.7.5: integrals with the expansion written out

RUBI's results for these rules only name `ExpandTrigReduce`.  Here the integral has the expansion itself:
a sum over multiple angles, over exponentials, or over binomial coefficients.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.7.5 #35, with the expansion written out -/
def rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluatedCorrected : CalculusRule := {rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluated with
  id := "integration.rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "multiple_angle_product_sum"⟩ (.args [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "r")), (.var "p"), (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "s")), (.var "q")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "F" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])), (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "r")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])), (.app1 .cos (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "s")))]) (.args [])]
  independent := ["a", "b", "p", "c", "d", "q", "r", "s"]
  description := "RUBI 4.7.5 #35, with a sum over multiple angles for F(a + b x) = cos(a + b x + r) and G(c + d x) = cos(c + d x + s)"}

/-- The heads `rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleProductSum, OSR.Heads.rewrites]

end OSR.Rubi
