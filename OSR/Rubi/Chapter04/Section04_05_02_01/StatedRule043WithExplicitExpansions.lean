module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules001To048

@[expose] public section

/-!
# Rubi section 4.5.2.1: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.5.2.1 #43, with the expansion written out -/
def rubi04_05_02_01Rule043TwoPowersOfLinearInCscUnevaluatedCorrected : CalculusRule := {rubi04_05_02_01Rule043TwoPowersOfLinearInCscUnevaluated with
  id := "integration.rubi04_05_02_01Rule043TwoPowersOfLinearInCscUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "n"), (.var "k")])) (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "k")))]) (.args [(.int 0), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.5.2.1 #43, with (c + d csc[e + f x])^n multiplied out by the binomial theorem"}

/-- The heads `rubi04_05_02_01Rule043TwoPowersOfLinearInCscUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_05_02_01Rule043TwoPowersOfLinearInCscUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
