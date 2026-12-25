module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter05.Section05_03_03.StatedRules001To022

@[expose] public section

/-!
# Rubi section 5.3.3: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 5.3.3 #19, with the expansion written out -/
def rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected : CalculusRule := {rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting with
  id := "integration.rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "d") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 5.3.3 #19, with (d + e x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 5.3.3 #20, with the expansion written out -/
def rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected : CalculusRule := {rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting with
  id := "integration.rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "d") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 5.3.3 #20, with (d + e x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
