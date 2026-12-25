module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.MultipleAngleSums
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules001To037
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules009To032

@[expose] public section

/-!
# Rubi section 4.1.10: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.10 #22, with the expansion written out -/
def rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluatedCorrected : CalculusRule := {rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated with
  id := "integration.rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "n"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "k")))]) (.args [(.int 0), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.1.10 #22, with (a + b sin[e + f x])^n multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 4.1.10 #17, with the expansion written out -/
def rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluatedCorrected : CalculusRule := {rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated with
  id := "integration.rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"osr1", "multiple_angle_sum"⟩ (.args [(.int 0), (.int 1), (.app2 .add (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.1.10 #17, with sin[e + f x]^n as a sum over multiple angles"}

/-- The heads `rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.multipleAngleSum]

end OSR.Rubi
