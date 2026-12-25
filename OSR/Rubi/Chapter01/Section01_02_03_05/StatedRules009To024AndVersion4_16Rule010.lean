module

public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.3.5 #23 -/
def rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.bind ⟨"arith1", "sum"⟩ "i" (.args [(.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))]) (.args [(.int 0), (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))]))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1))) (.bind ⟨"arith1", "sum"⟩ "i" (.args [(.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.var "i") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))])))) (.pow (.var "x") (.var "i"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.var "i")) (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.var "i"))]))))) (.pow (.var "x") (.app2 .add (.var "n") (.var "i")))))]) (.args [(.int 0), (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))]))))]
  independent := ["a", "b", "n", "c", "n2", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.app2 .mul (.int 2) (.var "n")) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]
  priority := 202950
  description := "RUBI 1.2.3.5 #23"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:23" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#23"

/-- The heads `rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.3.5 #18 -/
def rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args []))])) (.pow (.var "x") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [])) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [])) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args []))]))) (.pow (.var "x") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args []))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args []))]))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [])) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.var "x") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [])) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [])) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.int 1))) (.pow (.var "x") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [])) (.app2 .mul (.int (-1)) (.var "n"))))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [])) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  independent := ["n", "a", "b", "c", "n2", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int (-1)),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [])) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0)]
  excluded := [(.var "x")]
  priority := 202955
  description := "RUBI 1.2.3.5 #18"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:18" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#18"

/-- The heads `rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.3.5 #25 -/
def rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "j" (.args [(.app2 .mul (.pow (.var "x") (.var "j")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "j") (.app2 .mul (.var "k") (.var "n")))])) (.pow (.var "x") (.app2 .mul (.var "k") (.var "n"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.var "j"))) (.pow (.var "n") (.int (-1)))) (.int 1))])))]) (.args [(.int 0), (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))]))))]
  independent := ["a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202956
  description := "RUBI 1.2.3.5 #25"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:25" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#25"

/-- The heads `rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.3.5 #19 -/
def rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.fn "Pq" (.args [(.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n"))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202958
  description := "RUBI 1.2.3.5 #19"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:19" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#19"

/-- The heads `rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.denominator]

/-- RUBI 1.2.3.5 #21 -/
def rubi01_02_03_05Rule020PolynomialInXPowerTimesTrinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_02_03_05Rule020PolynomialInXPowerTimesTrinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P3" (.args [(.pow (.var "x") (.var "n"))])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .mul (.var "c") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 2)])))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.app2 .add (.app2 .mul (.var "c") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)])))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .mul (.var "c") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 2)]))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int 2))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .mul (.var "c") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)])))))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.var "c") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)]))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.var "n") (.var "p"))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int 2))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.var "c") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 2)]))))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1)))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["n", "a", "b", "c", "n2", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args []),
    .ge (.int 3) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202960
  description := "RUBI 1.2.3.5 #21"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:21" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#21"

/-- The heads `rubi01_02_03_05Rule020PolynomialInXPowerTimesTrinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_05Rule020PolynomialInXPowerTimesTrinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.3.5 #22 -/
def rubi01_02_03_05Rule021PolynomialInXPowerTimesTrinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_02_03_05Rule021PolynomialInXPowerTimesTrinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.pow (.var "x") (.var "n"))])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.app2 .add (.app2 .mul (.var "c") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "c") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.var "n") (.var "p"))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.app2 .add (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "c") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["n", "a", "b", "c", "n2", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202961
  description := "RUBI 1.2.3.5 #22"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:22" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#22"

/-- The heads `rubi01_02_03_05Rule021PolynomialInXPowerTimesTrinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_05Rule021PolynomialInXPowerTimesTrinomialPowerReduction.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- RUBI 1.2.3.5 #13 -/
def rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202963
  description := "RUBI 1.2.3.5 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:13" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#13"

/-- The heads `rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.2.3.5 #14 -/
def rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n"))])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "v1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["v0", "v1", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202964
  description := "RUBI 1.2.3.5 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:14" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#14"

/-- The heads `rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.2.3.5 #10 -/
def rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting : CalculusRule where
  id := "integration.rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["n", "a", "b", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202966
  description := "RUBI 1.2.3.5 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:10" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#10"

/-- The heads `rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

end

end OSR.Rubi
