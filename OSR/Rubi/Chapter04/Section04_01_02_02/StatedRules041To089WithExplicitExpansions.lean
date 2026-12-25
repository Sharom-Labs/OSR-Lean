module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules011To097

@[expose] public section

/-!
# Rubi section 4.1.2.2: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.2.2 #41, with the expansion written out -/
def rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingCorrected : CalculusRule := {rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting with
  id := "integration.rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 4.1.2.2 #41, with (a + b sin[e + f x])^m multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 4.1.2.2 #52, with the expansion written out -/
def rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingCorrected : CalculusRule := {rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting with
  id := "integration.rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 4.1.2.2 #52, with (a + b sin[e + f x])^m multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 4.1.2.2 #89, with the expansion written out -/
def rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewritingCorrected : CalculusRule := {rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewriting with
  id := "integration.rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 4.1.2.2 #89, with (a + b sin[e + f x])^m multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
