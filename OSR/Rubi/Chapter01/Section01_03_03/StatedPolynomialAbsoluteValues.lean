module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.3.3: variants with absolute values

Over ℝ, |v| in a symbolic power or a logarithm has a value where v < 0.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.3 #15, with absolute values. -/
def rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingCorrected : CalculusRule where
  id := "integration.rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.pow (.var "x") (.var "r")) (.fn "Px" (.args [(.var "x")]))) (.var "p")) (.fn "Fx" (.args [(.var "x")])))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "x") (.var "r")) (.fn "Px" (.args [(.var "x")]))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app1 .abs (.fn "Px" (.args [(.var "x")]))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app1 .abs (.fn "Px" (.args [(.var "x")]))) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))))]
  independent := ["r", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]
  priority := 203113
  description := "RUBI 1.3.3 #15, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:15" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#15"

/-- The heads of `rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingCorrected`. -/
noncomputable def rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingCorrected.heads : List HeadSemantics := [Heads.isPolynomial]

end OSR.Rubi
