module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.2.3.4 #65, with c d^2 - b d e + a e^2 ≠ 0. -/
def rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 11945
  description := "RUBI 1.2.3.4 #65"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:65" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#65"

theorem rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.conditions rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.body rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.result rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, ⟨H9, H10⟩, H11⟩, H12, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz1)
  have hz2 : f ^ (2 * k1) = (f ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := 2 * (k1 : 𝕜)) (r := (f ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : f ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz4 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (f * x) ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := f * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (f * x) m
      * (((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H11 H13 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1 + c * (x ^ k1) ^ 2) (e := p + 1) (r := P.pow (a + b
      * x ^ k1 + c * (x ^ k1) ^ 2) p * (a + b * x ^ k1 + c * (x ^ k1) ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨hp4.1, hp1.1⟩, ⟨hp1.1, hp2.1⟩, H11⟩, ⟨hp4.1, ⟨hp1.1, hp2.1⟩, hp5.1⟩, hp1.1, H13⟩,
      ⟨⟨hp3.1, H7⟩, hp3.1, H7⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (a + b * X2 + c * X2 ^ 2) p = X4 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_real : rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_complex : rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.3.4 #66, with c d^2 + a e^2 ≠ 0. -/
def rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "f") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 5580
  description := "RUBI 1.2.3.4 #66"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:66" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#66"

theorem rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.conditions rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.body rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.result rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p,
      env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz2 : f ^ (2 * k1) = (f ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := 2 * (k1 : 𝕜)) (r := (f ^ k1) ^ 2) (2 * k1) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : f ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz4 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (f * x) ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := f * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (f * x) m
      * (((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H9 H11 ⊢
  have hp5 := L.shift (v := a + c * (x ^ k1) ^ 2) (e := p + 1) (r := P.pow (a + c
      * (x ^ k1) ^ 2) p * (a + c * (x ^ k1) ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨hp4.1, hp2.1⟩, hp1.1, H9⟩, ⟨hp4.1, hp1.1, hp5.1⟩, hp2.1, H11⟩, ⟨⟨hp3.1, H6⟩, hp3.1,
      H6⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (a + c * X2 ^ 2) p = X4 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_real : rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_complex : rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.3.4 #67, with c d^2 - b d e + a e^2 ≠ 0. -/
def rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "n")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")) (.pow (.var "f") (.var "n"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 5590
  description := "RUBI 1.2.3.4 #67"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:67" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#67"

theorem rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.conditions rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.body rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.result rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, -, Hg2, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, ⟨H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz2 : f ^ (-k1) = (f ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (f * x) ^ (-k1) = (f ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz2, hz3]
  have hp4 := L.shift (v := f * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (f * x) m * ((f ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H10 H12 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1 + c * (x ^ k1) ^ 2) (e := p + 1) (r := P.pow (a + b
      * x ^ k1 + c * (x ^ k1) ^ 2) p * (a + b * x ^ k1 + c * (x ^ k1) ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨hp4.1, hp1.1⟩, ⟨hp1.1, hp2.1⟩, H10⟩, ⟨hp4.1, ⟨hp1.1, hp2.1⟩, hp5.1⟩, hp1.1, H12⟩,
      ⟨⟨hp3.1, H6⟩, hp3.1, H6⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (a + b * X2 + c * X2 ^ 2) p = X4 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_real : rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_complex : rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
