module

public import OSR.Core.Calculus
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.2.3.4 #109 -/
def rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:109"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.app2 .add (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.app2 .add (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2)) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "a", "b", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.nint (.var "m")),
    .or (.or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.gt (.var "f") (.int 0)),
    .ne (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)) (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2)) (.int 0)]
  priority := 202848
  description := "RUBI 1.2.3.4 #109"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:109" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#109"

/-- RUBI 1.2.3.4 #110 -/
def rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:110"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.app2 .add (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.int 2))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.int 2))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.app2 .add (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.int 2)) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "a", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)) (.int 0),
    .int (.var "m"),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .gt (.var "m") (.int 0),
    .gt (.var "n") (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.int 2)) (.int 0)]
  priority := 202849
  description := "RUBI 1.2.3.4 #110"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:110" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#110"

/-- RUBI 1.2.3.4 #111 -/
def rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:111"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.app2 .add (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.app2 .add (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2)) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "a", "b", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.nint (.var "m")),
    .or (.or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.gt (.var "f") (.int 0)),
    .ne (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)) (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2)) (.int 0)]
  priority := 202850
  description := "RUBI 1.2.3.4 #111"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:111" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#111"

/-- RUBI 1.2.3.4 #112 -/
def rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:112"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.app2 .add (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.int 2))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.int 2))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.app2 .add (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.int 2)) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "a", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.int 1),
    .ne (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.int 2)) (.int 0)]
  priority := 202851
  description := "RUBI 1.2.3.4 #112"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:112" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#112"

/-- RUBI 1.2.3.4 #113 -/
def rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:113"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))) (.var "I1")) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "a", "b", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202852
  description := "RUBI 1.2.3.4 #113"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:113" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#113"

/-- RUBI 1.2.3.4 #114 -/
def rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:114"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "a", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202853
  description := "RUBI 1.2.3.4 #114"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:114" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#114"

end

end OSR.Rubi
