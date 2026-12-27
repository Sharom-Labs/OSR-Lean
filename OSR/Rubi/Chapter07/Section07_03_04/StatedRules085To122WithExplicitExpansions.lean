module

public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules083To096WithPowersOfLinearInArccothOrArctanh
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules109To127WithPowersOfQuadraticBinomial

@[expose] public section

/-!
# Rubi section 7.3.4: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.3.4 #85, with the expansion written out -/
def rubi07_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhUnevaluatedCorrected : CalculusRule := {rubi07_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhUnevaluated with
  id := "integration.rubi07_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "q"), (.var "k")])) (.pow (.var "d") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))) (.var "k")))]) (.args [(.int 0), (.var "q")])))]
  conditions := [.int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 7.3.4 #85, with (d + e x^2)^q multiplied out by the binomial theorem"}

/-- The heads `rubi07_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 7.3.4 #86, with the expansion written out -/
def rubi07_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothUnevaluatedCorrected : CalculusRule := {rubi07_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothUnevaluated with
  id := "integration.rubi07_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "q"), (.var "k")])) (.pow (.var "d") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))) (.var "k")))]) (.args [(.int 0), (.var "q")])))]
  conditions := [.int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 7.3.4 #86, with (d + e x^2)^q multiplied out by the binomial theorem"}

/-- The heads `rubi07_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 7.3.4 #121, with the expansion written out -/
def rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewritingCorrected : CalculusRule := {rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting with
  id := "integration.rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "f") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "g") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 7.3.4 #121, with (f + g x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 7.3.4 #122, with the expansion written out -/
def rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewritingCorrected : CalculusRule := {rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting with
  id := "integration.rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "f") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "g") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 7.3.4 #122, with (f + g x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
