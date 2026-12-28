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

/-- Retain the degree balance and integrality needed by the product of powers. -/
def rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterOrder : CalculusRule :=
  { rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p:2"
    conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
      .int (.var "p")] }

private theorem rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterOrder.conditions rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterOrder.body rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterOrder.result rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterOrder, rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c,
      env "r" = r, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩⟩ := hc
  obtain ⟨H9, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + (k1 : 𝕜) * q) (r := P.pow x m
      * P.pow x q ^ k1) 1 k1 0 H9 H10
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H11 H10
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * (n + -1 * q)) (r := P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹) 1 (-1) 0 H12 H10
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
      * a ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q)) (e := (k1 : 𝕜)) (r := (P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
      * a) ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1 * q) = (P.pow x (2
          * n + -1 * q) * c + P.pow x n * b + P.pow x q * a) by ring, ])
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H10)
  have hn2 : a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
        * (P.pow x q)⁻¹) = ((P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
        * a)) / (P.pow x q) by (generalize P.pow x (2 * n + -1 * q) = X4 at *; generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring)]
    exact div_ne_zero (hn1) ((L.pow_ne H10))
  have hz1 : P.pow x q ^ (-k1) = (P.pow x q ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H10) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x (2 * n + -1 * q) * c + P.pow x n
      * b + P.pow x q * a) ^ k1 * (P.pow x q ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
          * (P.pow x q)⁻¹) = (P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q * a)
          * P.pow x q ^ (-1 : ℤ) by (generalize P.pow x (2 * n + -1 * q) = X4 at *; generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨hp1.1, ⟨hp2.1, hp3.1⟩, hp5.1⟩, ?_⟩
  have hx2 : P.pow x q ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H10))
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow x (2 * n + -1 * q) = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize (X4 * c + X3 * b + X2 * a) ^ k1 = X6 at *
  field_simp

theorem rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterOrder_holds_real : rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterOrder.HoldsForAllExponents .real := rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterOrder_holds_complex : rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule002XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterOrder_holds_of_laws InterpretationLaws.complex

/-- Retain the degree balance and nonzero written divisors, without order selectors. -/
def rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p:9"
    conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
      .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))))) (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))))) (.int 1)) (.int 0),
      .ne (.var "c") (.int 0)] }

private theorem rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c,
      env "r" = r, env "p" = p at *
  obtain ⟨rfl, H2, H3, H8⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hmq := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + q)
    (r := P.pow x m * P.pow x q) 1 1 0 H10 H11 rfl (by push_cast; ring) (by simp)
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q)
    (r := (P.pow x q)⁻¹ * P.pow x n ^ 2) (-1) 2 0 H11 H12 rfl (by push_cast; ring) (by simp)
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + q + 1)
    (r := P.pow x m * P.pow x q * ((P.pow x n)⁻¹ * x)) 1 (-1) 1 hmq.1 H12 rfl (by push_cast; ring) (by rw [hmq.2]; simp; ring)
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q)
    (r := (P.pow x q)⁻¹ * P.pow x n) (-1) 1 0 H11 H12 rfl (by push_cast; ring) (by simp)
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + q + 1 + -1)
    (r := P.pow x m * P.pow x q * (P.pow x n)⁻¹) 1 (-1) 0 hmq.1 H12 rfl (by push_cast; ring) (by rw [hmq.2]; simp)
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q + -1)
    (r := (P.pow x q)⁻¹ * (P.pow x n * x⁻¹)) (-1) 1 (-1) H11 H12 rfl (by push_cast; ring) (by simp; ring)
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
    (by push_cast; ring) (by simp)
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q + -1)
    (r := (P.pow x q)⁻¹ * (P.pow x n ^ 2 * x⁻¹)) (-1) 2 (-1) H11 H12 rfl (by push_cast; ring) (by simp; ring)
  have hmq2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + 2 * q)
    (r := P.pow x m * P.pow x q ^ 2) 1 2 0 H10 H11 rfl (by push_cast; ring) (by simp)
  have hp10 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * (n + -1 * 2 * q))
    (r := P.pow x m * P.pow x q ^ 2 * (P.pow x n)⁻¹) 1 (-1) 0 hmq2.1 H12 rfl (by push_cast; ring) (by rw [hmq2.2]; simp)
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H14 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) (e := p + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2))⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp12 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c
      * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2))⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp11.2, hp12.2]
  refine ⟨⟨⟨hp10.1, hp4.1⟩, ⟨⟨H11, H12⟩, hp2.1⟩, hp12.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨⟨H11, H12⟩,
      hp2.1⟩, H14⟩, mul_ne_zero (mul_ne_zero (H8) (H2)) (H3)⟩,
      mul_ne_zero (mul_ne_zero (H8) (H2)) (H3)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H11)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H12)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H14)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2) = D1 at *
  generalize eD2 : m + p * (2 * n + -1 * q) + 1 = D2 at *
  generalize eD3 : m + p * q + (n + -1 * q) * (2 * p + -1 * 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule009XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Retain the degree balance and nonzero written divisors, without order selectors. -/
def rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p:15"
    conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "n") (.var "q"),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c,
      env "r" = r, env "p" = p at *
  obtain ⟨rfl, H1, Hn, hn3⟩ := hc
  obtain ⟨H8, ⟨⟨H9, H10⟩, H11⟩, H12⟩ := hF
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q)
    (r := (P.pow x q)⁻¹ * P.pow x n ^ 2) (-1) 2 0 H9 H10 rfl (by push_cast; ring) (by simp)
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1)
    (r := P.pow x m * ((P.pow x n)⁻¹ * x)) 1 (-1) 1 H8 H10 rfl (by push_cast; ring) (by simp; ring)
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q)
    (r := (P.pow x q)⁻¹ * P.pow x n) (-1) 1 0 H9 H10 rfl (by push_cast; ring) (by simp)
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1 + -1)
    (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H8 H10 rfl (by push_cast; ring) (by simp)
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q + -1)
    (r := (P.pow x q)⁻¹ * (P.pow x n * x⁻¹)) (-1) 1 (-1) H9 H10 rfl (by push_cast; ring) (by simp; ring)
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp)
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q + -1)
    (r := (P.pow x q)⁻¹ * (P.pow x n ^ 2 * x⁻¹)) (-1) 2 (-1) H9 H10 rfl (by push_cast; ring) (by simp; ring)
  have hp10 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n)
    (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H8 H10 rfl (by push_cast; ring) (by simp)
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H12 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp12 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * (P.pow x n) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c
      * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp11.2, hp12.2]
  have hn1 : q - n ≠ 0 := sub_ne_zero.mpr (Ne.symm Hn)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : (n + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (n + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (q - n) * (4 * a
        * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) (hn3)
  refine ⟨⟨⟨hp10.1, hp4.1⟩, ⟨⟨H9, H10⟩, hp2.1⟩, hp11.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨⟨H9, H10⟩, hp2.1⟩,
      hp11.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H9)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H10)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn5 : n + -1 * q ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : n + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule015XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
