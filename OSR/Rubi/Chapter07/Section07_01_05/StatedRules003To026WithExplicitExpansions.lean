module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules005To027AndUnreleasedRules021To027

@[expose] public section

/-!
# Rubi section 7.1.5: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.1.5 #3, with the expansion written out -/
def rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluatedCorrected : CalculusRule := {rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated with
  id := "integration.rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "d") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 7.1.5 #3, with (d + e x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 7.1.5 #7, with the expansion written out -/
def rubi07_01_05Rule007PolynomialTimesPowerOfLinearInArcsinhUnevaluatedCorrected : CalculusRule := {rubi07_01_05Rule007PolynomialTimesPowerOfLinearInArcsinhUnevaluated with
  id := "integration.rubi07_01_05Rule007PolynomialTimesPowerOfLinearInArcsinhUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 7.1.5 #7, with Px(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi07_01_05Rule007PolynomialTimesPowerOfLinearInArcsinhUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi07_01_05Rule007PolynomialTimesPowerOfLinearInArcsinhUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 7.1.5 #13, with the expansion written out -/
def rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingCorrected : CalculusRule := {rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting with
  id := "integration.rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "f") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "g") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 7.1.5 #13, with (f + g x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 7.1.5 #26, with the expansion written out -/
def rubi07_01_05Rule026PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluatedCorrected : CalculusRule := {rubi07_01_05Rule026PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated with
  id := "integration.rubi07_01_05Rule026PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 7.1.5 #26, with Px(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi07_01_05Rule026PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi07_01_05Rule026PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
