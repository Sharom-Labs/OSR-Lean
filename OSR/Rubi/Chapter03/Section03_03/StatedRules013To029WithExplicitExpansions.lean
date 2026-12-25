module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To057
public import OSR.Rubi.Chapter03.Section03_03.StatedRules016To062AndUnreleasedRules055To060

@[expose] public section

/-!
# Rubi section 3.3: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.3 #13, with the expansion written out -/
def rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluatedCorrected : CalculusRule := {rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated with
  id := "integration.rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "q"), (.var "k")])) (.pow (.var "f") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "g") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "q")])))]
  conditions := [.int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 3.3 #13, with (f + g x)^q multiplied out by the binomial theorem"}

/-- The heads `rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 3.3 #29, with the expansion written out -/
def rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluatedCorrected : CalculusRule := {rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluated with
  id := "integration.rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Polyx" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Polyx" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Polyx" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Polyx" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 3.3 #29, with Polyx(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
