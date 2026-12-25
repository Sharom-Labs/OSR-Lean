module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028

@[expose] public section

/-!
# Rubi section 4.1.1.3: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.1.3 #5, with the expansion written out -/
def rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluatedCorrected : CalculusRule := {rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated with
  id := "integration.rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 4.1.1.3 #5, with (a + b sin[e + f x])^m multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 4.1.1.3 #17, with the expansion written out -/
def rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluatedCorrected : CalculusRule := {rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated with
  id := "integration.rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 4.1.1.3 #17, with (a + b sin[e + f x])^m multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
