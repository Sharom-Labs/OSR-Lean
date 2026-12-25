module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.3.5: variants with absolute values

Over ℝ, |v| in a symbolic power or a logarithm has a value where v < 0, and ½ ln|(1 + w)/(1 - w)| where |w| > 1, where arctanh(w) has none.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.3.5 #15, with absolute values. -/
def rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected : CalculusRule where
  id := "integration.rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "p")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.app1 .ln (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.fn "Pq" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "p"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .defined (.pow (.var "c") (.var "p")),
    .defined (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))]
  priority := 202952
  description := "RUBI 1.2.3.5 #15, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:15" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#15"

/-- The heads of `rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected`. -/
noncomputable def rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.3.5 #16, with absolute values. -/
def rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected : CalculusRule where
  id := "integration.rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "p")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "c") (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "c") (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))) (.int (-1)))))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.fn "Pq" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.pow (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .nint (.var "p"),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .defined (.pow (.var "c") (.var "p")),
    .defined (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))]
  priority := 202953
  description := "RUBI 1.2.3.5 #16, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:16" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#16"

/-- The heads of `rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected`. -/
noncomputable def rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

end OSR.Rubi
