module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRules001To024

@[expose] public section

/-!
# Rubi section 4.5.1.4: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.5.1.4 #8, with the expansion written out -/
def rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluatedCorrected : CalculusRule := {rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated with
  id := "integration.rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "n"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "k")))]) (.args [(.int 0), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.5.1.4 #8, with (a + b csc[c + d x])^n multiplied out by the binomial theorem"}

/-- The heads `rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 4.5.1.4 #19, with the expansion written out -/
def rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluatedCorrected : CalculusRule := {rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated with
  id := "integration.rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "n"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "k")))]) (.args [(.int 0), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.5.1.4 #19, with (a + b csc[c + d x])^n multiplied out by the binomial theorem"}

/-- The heads `rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
