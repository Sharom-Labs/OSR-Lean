module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter07.Section07_03_03.StatedRules001To022

@[expose] public section

/-!
# Rubi section 7.3.3: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.3.3 #19, with the expansion written out -/
def rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewritingCorrected : CalculusRule := {rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting with
  id := "integration.rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "d") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 7.3.3 #19, with (d + e x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 7.3.3 #20, with the expansion written out -/
def rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewritingCorrected : CalculusRule := {rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting with
  id := "integration.rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "d") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 7.3.3 #20, with (d + e x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
