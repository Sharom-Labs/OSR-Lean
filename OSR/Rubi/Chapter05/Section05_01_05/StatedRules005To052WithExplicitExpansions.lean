module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules009To054AndUnreleasedRules041To054

@[expose] public section

/-!
# Rubi section 5.1.5: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 5.1.5 #5, with the expansion written out -/
def rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluatedCorrected : CalculusRule := {rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluated with
  id := "integration.rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "d") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 5.1.5 #5, with (d + e x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 5.1.5 #6, with the expansion written out -/
def rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluatedCorrected : CalculusRule := {rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluated with
  id := "integration.rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "d") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 5.1.5 #6, with (d + e x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 5.1.5 #13, with the expansion written out -/
def rubi05_01_05Rule013PolynomialTimesPowerOfLinearInArcsinUnevaluatedCorrected : CalculusRule := {rubi05_01_05Rule013PolynomialTimesPowerOfLinearInArcsinUnevaluated with
  id := "integration.rubi05_01_05Rule013PolynomialTimesPowerOfLinearInArcsinUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 5.1.5 #13, with Px(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi05_01_05Rule013PolynomialTimesPowerOfLinearInArcsinUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule013PolynomialTimesPowerOfLinearInArcsinUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 5.1.5 #14, with the expansion written out -/
def rubi05_01_05Rule014PolynomialTimesPowerOfLinearInArccosUnevaluatedCorrected : CalculusRule := {rubi05_01_05Rule014PolynomialTimesPowerOfLinearInArccosUnevaluated with
  id := "integration.rubi05_01_05Rule014PolynomialTimesPowerOfLinearInArccosUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 5.1.5 #14, with Px(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi05_01_05Rule014PolynomialTimesPowerOfLinearInArccosUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule014PolynomialTimesPowerOfLinearInArccosUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 5.1.5 #25, with the expansion written out -/
def rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingCorrected : CalculusRule := {rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting with
  id := "integration.rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "f") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "g") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 5.1.5 #25, with (f + g x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 5.1.5 #26, with the expansion written out -/
def rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingCorrected : CalculusRule := {rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting with
  id := "integration.rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "f") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "g") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 5.1.5 #26, with (f + g x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 5.1.5 #51, with the expansion written out -/
def rubi05_01_05Rule051PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluatedCorrected : CalculusRule := {rubi05_01_05Rule051PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated with
  id := "integration.rubi05_01_05Rule051PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 5.1.5 #51, with Px(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi05_01_05Rule051PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule051PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 5.1.5 #52, with the expansion written out -/
def rubi05_01_05Rule052PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluatedCorrected : CalculusRule := {rubi05_01_05Rule052PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated with
  id := "integration.rubi05_01_05Rule052PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 5.1.5 #52, with Px(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi05_01_05Rule052PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule052PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
