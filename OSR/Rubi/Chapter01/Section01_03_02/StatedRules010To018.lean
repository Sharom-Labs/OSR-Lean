module

public import OSR.Core.Calculus
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.2: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.3.2 #10 -/
def rubi01_03_02Rule010QuadraticOverQuarticClosedForm : CalculusRule where
  id := "integration.rubi01_03_02Rule010QuadraticOverQuarticClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:10"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.var "C") (.int 2))) (.pow (.app2 .root (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2)) (.int (-1)))) (.app1 .arctanh (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "C") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "C")) (.var "e")) (.var "x"))) (.pow (.app2 .root (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2)) (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "C") (.int 2))) (.pow (.app2 .root (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2)) (.int (-1)))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "C") (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "B")) (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.var "B") (.int 2))) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "C")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 12) (.var "A")) (.var "B")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "C")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "e")))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "C")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "e")))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.pow (.var "C") (.int 2))) (.var "e")) (.pow (.var "x") (.int 3))))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2)) (.app2 .add (.pow (.var "B") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "C")))) (.int (-1)))))))
  independent := ["A", "B", "C", "a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "B") (.int 2)) (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "C")) (.app2 .add (.app2 .mul (.var "b") (.var "C")) (.app2 .mul (.var "A") (.var "d"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "B")) (.app2 .add (.app2 .mul (.var "c") (.var "C")) (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "e"))))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "B") (.int 2))) (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.var "a")) (.pow (.var "C") (.int 3)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "B") (.int 3))) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "B")) (.var "C")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "A")) (.app2 .add (.pow (.var "B") (.int 2)) (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "C")))) (.var "e"))) (.int 0),
    .gt (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203086
  description := "RUBI 1.3.2 #10"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:10" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#10"

/-- RUBI 1.3.2 #11 -/
def rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm : CalculusRule where
  id := "integration.rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.var "C") (.int 2))) (.pow (.app2 .root (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int (-8)) (.var "A")) (.pow (.var "e") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2)) (.int (-1)))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "C") (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x")))) (.pow (.app2 .root (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int (-8)) (.var "A")) (.pow (.var "e") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2)) (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "C") (.int 2))) (.pow (.app2 .root (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int (-8)) (.var "A")) (.pow (.var "e") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2)) (.int (-1)))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "C") (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.app2 .mul (.var "c") (.var "C")) (.app2 .mul (.var "A") (.var "e")))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "C")) (.var "d")) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "C")) (.var "e")) (.pow (.var "x") (.int 3))))) (.pow (.app2 .mul (.var "A") (.app2 .root (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int (-8)) (.var "A")) (.pow (.var "e") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2))) (.int (-1)))))))
  independent := ["A", "C", "a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "C")) (.app2 .mul (.var "A") (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "C") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "A") (.int 2))) (.var "e"))) (.int 0),
    .gt (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int (-8)) (.var "A")) (.pow (.var "e") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203087
  description := "RUBI 1.3.2 #11"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:11" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#11"

/-- RUBI 1.3.2 #12 -/
def rubi01_03_02Rule012QuadraticOverQuarticClosedForm : CalculusRule where
  id := "integration.rubi01_03_02Rule012QuadraticOverQuarticClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "C") (.int 2))) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2)) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "C") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "C")) (.var "e")) (.var "x"))) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2)) (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.var "C") (.int 2))) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2)) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .mul (.var "C") (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "B")) (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.var "B") (.int 2))) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "C")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 12) (.var "A")) (.var "B")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "C")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "e")))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "C")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "e")))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.pow (.var "C") (.int 2))) (.var "e")) (.pow (.var "x") (.int 3))))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2)) (.app2 .add (.pow (.var "B") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "C")))) (.int (-1)))))))
  independent := ["A", "B", "C", "a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "B") (.int 2)) (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "C")) (.app2 .add (.app2 .mul (.var "b") (.var "C")) (.app2 .mul (.var "A") (.var "d"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "B")) (.app2 .add (.app2 .mul (.var "c") (.var "C")) (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "e"))))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "B") (.int 2))) (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.var "a")) (.pow (.var "C") (.int 3)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "B") (.int 3))) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "B")) (.var "C")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "A")) (.app2 .add (.pow (.var "B") (.int 2)) (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "C")))) (.var "e"))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203088
  description := "RUBI 1.3.2 #12"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:12" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#12"

/-- RUBI 1.3.2 #13 -/
def rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm : CalculusRule where
  id := "integration.rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "C") (.int 2))) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.int (-8)) (.var "A")) (.pow (.var "e") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2)) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .add (.app2 .mul (.var "C") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "C")) (.var "e")) (.var "x"))) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.int (-8)) (.var "A")) (.pow (.var "e") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2)) (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.var "C") (.int 2))) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.int (-8)) (.var "A")) (.pow (.var "e") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2)) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.var "c") (.var "C")) (.app2 .mul (.var "A") (.var "e")))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "C")) (.var "d")) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "C")) (.var "e")) (.pow (.var "x") (.int 3))))) (.pow (.app2 .mul (.var "A") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.int (-8)) (.var "A")) (.pow (.var "e") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 2))) (.int (-1)))))))
  independent := ["A", "C", "a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "C")) (.app2 .mul (.var "A") (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "C") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "A") (.int 2))) (.var "e"))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int (-8)) (.var "A")) (.pow (.var "e") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))),
    .ne (.var "C") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203089
  description := "RUBI 1.3.2 #13"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:13" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#13"

/-- RUBI 1.3.2 #4 -/
def rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution : CalculusRule where
  id := "integration.rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.var "B") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-3)) (.pow (.var "d") (.int 4))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 16) (.var "c")) (.pow (.var "d") (.int 2))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 64)) (.var "b")) (.var "d")) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.int 256) (.var "a")) (.pow (.var "e") (.int 3)))) (.pow (.app2 .mul (.int 256) (.pow (.var "e") (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.pow (.var "d") (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "d")) (.var "e"))) (.app2 .mul (.app2 .mul (.int 8) (.var "b")) (.pow (.var "e") (.int 2)))) (.var "x")) (.pow (.app2 .mul (.int 8) (.pow (.var "e") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.int 3) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.var "c")) (.var "e")))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 8) (.var "e")) (.int (-1))))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .mul (.var "d") (.pow (.app2 .mul (.int 4) (.var "e")) (.int (-1)))) (.var "x")))]
  independent := ["A", "B", "a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e"))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203092
  description := "RUBI 1.3.2 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:4" "1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p.m#4"

/-- RUBI 1.3.2 #5 -/
def rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm : CalculusRule where
  id := "integration.rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "a") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.var "c")))) (.int 2))) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "b")) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.var "c")))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "a") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))))
  independent := ["f", "g", "d", "e", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0),
    .eq (.app2 .add (.var "f") (.var "g")) (.int 0),
    .gt (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.var "c")))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 203093
  description := "RUBI 1.3.2 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:5" "1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p.m#5"

/-- RUBI 1.3.2 #6 -/
def rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm : CalculusRule where
  id := "integration.rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "a") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.var "c")))) (.int 2))) (.int (-1)))) (.app1 .arctanh (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "b")) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.var "c")))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "a") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))))
  independent := ["f", "g", "d", "e", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0),
    .eq (.app2 .add (.var "f") (.var "g")) (.int 0),
    .gt (.int 0) (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.var "c")))),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 203094
  description := "RUBI 1.3.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:6" "1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p.m#6"

end

end OSR.Rubi
