module

public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules080To090OfXPower
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules121To161WithLogarithmsAndGeneralForms

@[expose] public section

/-!
# Rubi section 5.3.4: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 5.3.4 #85, with the expansion written out -/
def rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluatedCorrected : CalculusRule := {rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated with
  id := "integration.rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "q"), (.var "k")])) (.pow (.var "d") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))) (.var "k")))]) (.args [(.int 0), (.var "q")])))]
  conditions := [.int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 5.3.4 #85, with (d + e x^2)^q multiplied out by the binomial theorem"}

/-- The heads `rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 5.3.4 #86, with the expansion written out -/
def rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluatedCorrected : CalculusRule := {rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated with
  id := "integration.rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "q"), (.var "k")])) (.pow (.var "d") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))) (.var "k")))]) (.args [(.int 0), (.var "q")])))]
  conditions := [.int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 5.3.4 #86, with (d + e x^2)^q multiplied out by the binomial theorem"}

/-- The heads `rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 5.3.4 #121, with the expansion written out -/
def rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewritingCorrected : CalculusRule := {rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting with
  id := "integration.rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "f") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "g") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  offCutComplex := []
  description := "RUBI 5.3.4 #121, with (f + g x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 5.3.4 #122, with the expansion written out -/
def rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewritingCorrected : CalculusRule := {rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting with
  id := "integration.rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "f") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "g") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  offCutComplex := []
  description := "RUBI 5.3.4 #122, with (f + g x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
