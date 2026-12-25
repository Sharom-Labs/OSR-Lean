module

public import OSR.Heads.Derivative
public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.3.4: variants with absolute values

Over ℝ, |v| in a symbolic power or a logarithm has a value where v < 0.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #17, with absolute values. -/
def rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected : CalculusRule where
  id := "integration.rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pm" (.args [(.var "x")])) (.pow (.fn "Qn" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.app1 .ln (.app1 .abs (.fn "Qn" (.args [(.var "x")]))))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.app2 .mul (.app2 .add (.fn "Pm" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.fn "Qn" (.args [(.var "x")])) (.int (-1)))))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "constant"⟩ "x" (.args [(.app2 .add (.fn "Pm" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))))]) (.args []),
    .ne (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .defined (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))]
  priority := 203132
  description := "RUBI 1.3.4 #17, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:17" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#17"

/-- The heads of `rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected`. -/
noncomputable def rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.constant, OSR.Heads.derivative]

/-- RUBI 1.3.4 #19, with absolute values. -/
def rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected : CalculusRule where
  id := "integration.rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pm" (.args [(.var "x")])) (.pow (.fn "Qn" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.app1 .ln (.app1 .abs (.fn "Qn" (.args [(.var "x")]))))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.fn "Pm" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")])))) (.pow (.fn "Qn" (.args [(.var "x")])) (.int (-1)))))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .ne (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .defined (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))]
  priority := 203134
  description := "RUBI 1.3.4 #19, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:19" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#19"

/-- The heads of `rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected`. -/
noncomputable def rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.derivative]

end OSR.Rubi
