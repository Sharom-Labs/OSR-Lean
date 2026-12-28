module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_02.StatedRules001To018
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Two-degree binomial recurrences with their written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the scale conditions and the nonzero divisors of the displayed recurrence. -/
def rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:11"
    conditions := [.ne (.var "n") (.var "j"),
      .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
      .ne (.var "a") (.int 0)] }

private theorem rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨Ho2, Ho3, Ho5, H3⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have H1 : c ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hsd1 := S.scale (c) (x) _ Ho3 H1 H8
  have hsc1 := L.alg.mul_base _ _ _ Ho3 hsd1 H8
  have hp1 := L.shift (v := c) (e := j + -1 * 1) (r := P.pow c j * c⁻¹) 1 (-1) hsc1.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1 * j + 1) (r := P.pow (c * x) m * (P.pow c j
      * P.pow x j)⁻¹ * (c * x)) 1 (-1) 1 H7 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1 * j + 1 + -1) (r := P.pow (c * x) m * (P.pow c j
      * P.pow x j)⁻¹) 1 (-1) 0 H7 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp4 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1 * j) (r := P.pow (c * x) m * (P.pow c j
      * P.pow x j)⁻¹) 1 (-1) 0 H7 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2]
  have hn1 : j - n ≠ 0 := fun h => Ho2 (by linear_combination -h)
  have hn2 : p + 1 ≠ 0 := Ho5
  have hn3 : a * (n + -1 * j) * (p + 1) ≠ 0 := by
    rw [show a * (n + -1 * j) * (p + 1) = (-1) * (j - n) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨hp6.1, ⟨H8, H9⟩, hp7.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, ⟨H8, H9⟩, hp7.1⟩, hn3⟩, hsc1.1, hn3⟩, ?_⟩
  have hx1 : P.pow c j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : P.pow x j ≠ 0 := (L.pow_ne H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : n + -1 * j ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow x j = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow c j = X4 at *
  generalize P.pow (a * X2 + b * X3) p = X5 at *
  generalize eD1 : n + -1 * j = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex .complex

/-- Keep the scale conditions and the nonzero divisors of the displayed recurrence. -/
def rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:12"
    conditions := [.or (.int (.var "j")) (.gt (.var "c") (.int 0)),
      .or (.int (.var "n")) (.gt (.var "c") (.int 0)),
      .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int 0),
      .ne (.var "b") (.int 0)] }

private theorem rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨Ho3, Ho4, H1, H6⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have H2 : c ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have hsd1 := S.scale (c) (x) _ Ho3 H2 H9
  have hsc1 := L.alg.mul_base _ _ _ Ho3 hsd1 H9
  have hsd2 := S.scale (c) (x) _ Ho4 H2 H10
  have hsc2 := L.alg.mul_base _ _ _ Ho4 hsd2 H10
  have hp1 := L.shift (v := c) (e := n + -1 * 1) (r := P.pow c n * c⁻¹) 1 (-1) hsc2.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1 * n + 1) (r := P.pow (c * x) m * (P.pow c n
      * P.pow x n)⁻¹ * (c * x)) 1 (-1) 1 H8 hsd2
      rfl (by push_cast; ring) (by rw [hsc2.2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := c) (e := n + -1 * j) (r := P.pow c n
      * (P.pow c j)⁻¹) 1 (-1) 0 hsc2.1 hsc1.1
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1 * n + 1 + -1) (r := P.pow (c * x) m * (P.pow c n
      * P.pow x n)⁻¹) 1 (-1) 0 H8 hsd2
      rfl (by push_cast; ring) (by rw [hsc2.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp5 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + j) (r := P.pow (c * x) m * (P.pow c j
      * P.pow x j)) 1 1 0 H8 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1 * (n + -1 * j)) (r := P.pow (c * x) m
      * (P.pow c j * P.pow x j) * (P.pow c n * P.pow x n)⁻¹) 1 (-1) 0 hp7.1 hsd2
      rfl (by push_cast; ring) (by rw [hp7.2, hsc2.2]; simp only [zpow_neg, zpow_ofNat, pow_zero,
          pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp8.2]
  have hp9 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp9.2, hp10.2]
  refine ⟨⟨hp8.1, ⟨H9, H10⟩, H11⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, ⟨H9, H10⟩, hp9.1⟩, mul_ne_zero (H6) (H1)⟩,
      hp3.1, mul_ne_zero (H6) (H1)⟩, ?_⟩
  have hx1 : P.pow c j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : P.pow c n ≠ 0 := (L.pow_ne hsc2.1)
  have hx3 : P.pow x n ≠ 0 := (L.pow_ne H10)
  have hx4 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow x j = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow c j = X4 at *
  generalize P.pow c n = X5 at *
  generalize P.pow (a * X2 + b * X3) p = X6 at *
  generalize eD1 : m + n * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex .complex

/-- Keep the scale conditions and the nonzero divisors of the displayed recurrence. -/
def rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:13"
    conditions := [.or (.int (.var "j")) (.gt (.var "c") (.int 0)),
      .or (.int (.var "n")) (.gt (.var "c") (.int 0)),
      .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1)) (.int 0),
      .ne (.var "a") (.int 0)] }

private theorem rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨Ho3, Ho4, Ho5, H3⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have H1 : c ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hsd1 := S.scale (c) (x) _ Ho3 H1 H8
  have hsc1 := L.alg.mul_base _ _ _ Ho3 hsd1 H8
  have hp1 := L.shift (v := c) (e := j + -1 * 1) (r := P.pow c j * c⁻¹) 1 (-1) hsc1.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1 * j + 1) (r := P.pow (c * x) m * (P.pow c j
      * P.pow x j)⁻¹ * (c * x)) 1 (-1) 1 H7 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hsd2 := S.scale (c) (x) _ Ho4 H1 H9
  have hsc2 := L.alg.mul_base _ _ _ Ho4 hsd2 H9
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := c) (e := n + -1 * j) (r := P.pow c n
      * (P.pow c j)⁻¹) 1 (-1) 0 hsc2.1 hsc1.1
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1 * j + 1 + -1) (r := P.pow (c * x) m * (P.pow c j
      * P.pow x j)⁻¹) 1 (-1) 0 H7 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp5 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1 * j) (r := P.pow (c * x) m * (P.pow c j
      * P.pow x j)⁻¹) 1 (-1) 0 H7 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp8 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + n + -1 * j) (r := P.pow c n * P.pow x n * (P.pow (c
      * x) m * (P.pow c j * P.pow x j)⁻¹)) 1 1 0 hsd2 hp7.1
      rfl (by push_cast; ring) (by rw [hsc2.2, hp7.2]; simp only [zpow_ofNat, pow_zero, pow_one,
          mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp8.2]
  have hp9 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp9.2, hp10.2]
  have hn1 : j * p + m + 1 ≠ 0 := fun h => Ho5 (by linear_combination h)
  have hn2 : a * (m + j * p + 1) ≠ 0 := by
    rw [show a * (m + j * p + 1) = a * (j * p + m + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  have hx1 : P.pow c j ≠ 0 := (L.pow_ne hsc1.1)
  have hn3 : a * (P.pow c n * (P.pow c j)⁻¹) * (m + j * p + 1) ≠ 0 := by
    rw [show a * (P.pow c n * (P.pow c j)⁻¹) * (m + j * p + 1) = (P.pow c n * a * (j
        * p + m + 1)) / (P.pow c j)
            by (generalize P.pow c n = X5 at *; generalize P.pow c j = X4 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((L.pow_ne hsc2.1)) (H3)) (hn1)) ((L.pow_ne hsc1.1))
  refine ⟨⟨hp8.1, ⟨H8, H9⟩, H10⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, ⟨H8, H9⟩, hp9.1⟩, hn2⟩, hp3.1, hn3⟩, ?_⟩
  have hx2 : P.pow c n ≠ 0 := (L.pow_ne hsc2.1)
  have hx3 : P.pow x j ≠ 0 := (L.pow_ne H8)
  have hx4 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : m + j * p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow x j = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow c j = X4 at *
  generalize P.pow c n = X5 at *
  generalize P.pow (a * X2 + b * X3) p = X6 at *
  generalize eD1 : m + j * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
