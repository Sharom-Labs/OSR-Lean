module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_02.StatedRules001To021
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Weighted improper power sums at their written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Retain the degree balance and nonzero written divisors, without order selectors. -/
def rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p:10"
    conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
      .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1)) (.int 0)] }

private theorem rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c,
      env "r" = r, env "p" = p at *
  obtain ⟨rfl, H2⟩ := hc
  obtain ⟨H9, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q)
    (r := (P.pow x q)⁻¹ * P.pow x n ^ 2) (-1) 2 0 H10 H11 rfl (by push_cast; ring) (by simp)
  have hp3 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
    (by push_cast; ring) (by simp)
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q + -1)
    (r := (P.pow x q)⁻¹ * (P.pow x n ^ 2 * x⁻¹)) (-1) 2 (-1) H10 H11 rfl (by push_cast; ring) (by simp; ring)
  have hp8 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + n)
    (r := P.pow x m * P.pow x n) 1 1 0 H9 H11 rfl (by push_cast; ring) (by simp)
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q)
    (r := (P.pow x q)⁻¹ * P.pow x n) (-1) 1 0 H10 H11 rfl (by push_cast; ring) (by simp)
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H13 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) (e := p + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c
      * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp10.2, hp11.2]
  refine ⟨⟨⟨hp8.1, hp9.1⟩, ⟨⟨H10, H11⟩, hp2.1⟩, hp11.1⟩, ⟨⟨⟨hp3.1, ⟨⟨H10, H11⟩, hp2.1⟩, H13⟩,
      H2⟩, H2⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H10)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2) = D1 at *
  generalize eD2 : m + p * q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule010XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Retain the degree balance and nonzero written divisors, without order selectors. -/
def rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p:11"
    conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
      .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))))) (.int 1)) (.int 0)] }

private theorem rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c,
      env "r" = r, env "p" = p at *
  obtain ⟨rfl, H2⟩ := hc
  obtain ⟨H9, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q)
    (r := (P.pow x q)⁻¹ * P.pow x n ^ 2) (-1) 2 0 H10 H11 rfl (by push_cast; ring) (by simp)
  have hp3 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
    (by push_cast; ring) (by simp)
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q + -1)
    (r := (P.pow x q)⁻¹ * (P.pow x n ^ 2 * x⁻¹)) (-1) 2 (-1) H10 H11 rfl (by push_cast; ring) (by simp; ring)
  have hp8 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + q) (r := P.pow x m * P.pow x q) 1 1 0 H9 H10
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q)
    (r := (P.pow x q)⁻¹ * P.pow x n) (-1) 1 0 H10 H11 rfl (by push_cast; ring) (by simp)
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H13 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) (e := p + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c
      * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp10.2, hp11.2]
  refine ⟨⟨⟨hp8.1, hp9.1⟩, ⟨⟨H10, H11⟩, hp2.1⟩, hp11.1⟩, ⟨⟨⟨hp3.1, ⟨⟨H10, H11⟩, hp2.1⟩, H13⟩,
      H2⟩, H2⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H10)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2) = D1 at *
  generalize eD2 : m + p * (2 * n + -1 * q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Retain the degree balance and nonzero written divisors, without order selectors. -/
def rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p:19"
    conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
      .ne (.var "a") (.int 0),
      .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1)) (.int 0)] }

private theorem rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c,
      env "r" = r, env "p" = p at *
  obtain ⟨rfl, H3, hn1⟩ := hc
  obtain ⟨H8, ⟨⟨H9, H10⟩, H11⟩, H12⟩ := hF
  have hmq := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * q)
    (r := P.pow x m * (P.pow x q)⁻¹) 1 (-1) 0 H8 H9 rfl (by push_cast; ring) (by simp)
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q)
    (r := (P.pow x q)⁻¹ * P.pow x n ^ 2) (-1) 2 0 H9 H10 rfl (by push_cast; ring) (by simp)
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * q + 1) (r := P.pow x m * (P.pow x q)⁻¹
      * x) 1 (-1) 1 H8 H9
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * q + 1 + -1) (r := P.pow x m
      * (P.pow x q)⁻¹) 1 (-1) 0 H8 H9
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp)
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q + -1)
    (r := (P.pow x q)⁻¹ * (P.pow x n ^ 2 * x⁻¹)) (-1) 2 (-1) H9 H10 rfl (by push_cast; ring) (by simp; ring)
  have hp8 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + n + -1 * q)
    (r := P.pow x m * (P.pow x q)⁻¹ * P.pow x n) 1 1 0 hmq.1 H10 rfl (by push_cast; ring) (by rw [hmq.2]; simp)
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q)
    (r := (P.pow x q)⁻¹ * P.pow x n) (-1) 1 0 H9 H10 rfl (by push_cast; ring) (by simp)
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H12 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c
      * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp10.2, hp11.2]
  have hn2 : a * (m + p * q + 1) ≠ 0 := by
    rw [show a * (m + p * q + 1) = a * (m + p * q + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨⟨hp8.1, hp9.1⟩, ⟨⟨H9, H10⟩, hp2.1⟩, H12⟩, ⟨⟨⟨hp3.1, ⟨⟨H9, H10⟩, hp2.1⟩, hp10.1⟩,
      hn2⟩, hn2⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : m + p * q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : m + p * q + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule019XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
