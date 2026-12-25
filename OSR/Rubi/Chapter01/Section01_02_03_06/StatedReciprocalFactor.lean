module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.3.6: the substitution y = 1/x with a factor in front, variant

With |y| for y in the symbolic power, that power has a value also for y < 0.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.3.6 #25, with absolute values -/
def rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionCorrected : CalculusRule where
  id := "integration.rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.fn "Pq" (.args [(.pow (.var "x") (.int (-1)))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (-2)) (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]
  priority := 202982
  description := "RUBI 1.2.3.6 #25, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:25" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#25"

/-- The heads of `rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionCorrected`. -/
noncomputable def rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialDegree]

end OSR.Rubi
