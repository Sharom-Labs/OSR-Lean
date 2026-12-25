module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.4.3 Miscellaneous algebraic functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.4.3 #62 -/
def rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution : CalculusRule where
  id := "integration.rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:62"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.pow (.var "x") (.int 2))])) (.int (-1))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 4))))) (.pow (.app2 .root (.fn "v" (.args [(.pow (.var "x") (.int 2))])) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.var "A") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "u" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "u" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "u" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.fn "v" (.args [(.pow (.var "x") (.int 2))])) (.int 2)) (.int (-1)))))]
  independent := ["A", "B"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .eq (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "B")) (.app2 .mul (.var "A") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "u" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "u" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])))) (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.int 0)]
  priority := 203240
  description := "RUBI 1.4.3 #62"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:62" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#62"

/-- The heads `rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

end

end OSR.Rubi
