module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules014To022

@[expose] public section

/-!
# Rubi section 4.1.1.1: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.1.1 #14, with the expansion written out -/
def rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluatedCorrected : CalculusRule := {rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluated with
  id := "integration.rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluatedCorrected"
  integrals := [("I1", .bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "n"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "k")))]) (.args [(.int 0), (.var "n")]))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.1.1.1 #14, with (a + b sin[c + d x])^n multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
