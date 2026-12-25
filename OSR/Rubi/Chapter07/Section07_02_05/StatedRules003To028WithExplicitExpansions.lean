module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules005To029AndUnreleasedRules023To029

@[expose] public section

/-!
# Rubi section 7.2.5: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.2.5 #3, with the expansion written out -/
def rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluatedCorrected : CalculusRule := {rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated with
  id := "integration.rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "d") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 7.2.5 #3, with (d + e x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 7.2.5 #7, with the expansion written out -/
def rubi07_02_05Rule007PolynomialTimesPowerOfLinearInArccoshUnevaluatedCorrected : CalculusRule := {rubi07_02_05Rule007PolynomialTimesPowerOfLinearInArccoshUnevaluated with
  id := "integration.rubi07_02_05Rule007PolynomialTimesPowerOfLinearInArccoshUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 7.2.5 #7, with Px(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi07_02_05Rule007PolynomialTimesPowerOfLinearInArccoshUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule007PolynomialTimesPowerOfLinearInArccoshUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 7.2.5 #15, with the expansion written out -/
def rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingCorrected : CalculusRule := {rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting with
  id := "integration.rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "f") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "g") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 7.2.5 #15, with (f + g x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 7.2.5 #28, with the expansion written out -/
def rubi07_02_05Rule028PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluatedCorrected : CalculusRule := {rubi07_02_05Rule028PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated with
  id := "integration.rubi07_02_05Rule028PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 7.2.5 #28, with Px(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi07_02_05Rule028PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule028PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
