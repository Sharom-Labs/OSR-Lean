module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_03.StatedRules001To007
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Weighted binomial recurrences with their written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The power shift works at all orders where the written divisions and scale split are valid. -/
def rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction with
    id := "integration.rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:4"
    conditions := [.eq (.var "jn") (.app2 .add (.var "j") (.var "n")),
      .or (.gt (.var "e") (.int 0)) (.int (.var "j")),
      .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

private theorem rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.conditions rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.body rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.result rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors, rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "jn" = jn,
      env "p" = p, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, Ho4, hn2⟩ := hc
  obtain ⟨⟨H10, ⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H10)
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := j + n) (r := P.pow x j * P.pow x n) 1 1 0 H11 H14
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hsd1 := S.scale (e) (x) _ Ho4.symm H2 H11
  have hsc1 := L.alg.mul_base _ _ _ Ho4.symm hsd1 H11
  have hp2 := L.shift (v := e) (e := j + -1 * 1) (r := P.pow e j * e⁻¹) 1 (-1) hsc1.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := e * x) (e := m + -1 * j + 1) (r := P.pow (e * x) m * (P.pow e j
      * P.pow x j)⁻¹ * (e * x)) 1 (-1) 1 H10 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := e * x) (e := m + -1 * j + 1 + -1) (r := P.pow (e * x) m * (P.pow e j
      * P.pow x j)⁻¹) 1 (-1) 0 H10 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp5 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := j + n + -1) (r := P.pow x j * P.pow x n
      * x⁻¹) 1 1 (-1) H11 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (v := e * x) (e := m + -1 * j) (r := P.pow (e * x) m * (P.pow e j
      * P.pow x j)⁻¹) 1 (-1) 0 H10 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H13 ⊢
  have hp8 := L.shift (v := a * P.pow x j + b * (P.pow x j
      * P.pow x n)) (e := p + 1) (r := P.pow (a * P.pow x j + b * (P.pow x j * P.pow x n)) p * (a
      * P.pow x j + b * (P.pow x j * P.pow x n))) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a * P.pow x j + b * (P.pow x j
      * P.pow x n)) (e := p + 1 + -1) (r := P.pow (a * P.pow x j + b * (P.pow x j
      * P.pow x n)) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2]
  have hn1 := right_ne_zero_of_mul hn2
  have hn := right_ne_zero_of_mul (left_ne_zero_of_mul hn2)
  have hb := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn2))
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn2))
  refine ⟨⟨hp7.1, ⟨H11, hp1.1⟩, hp8.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, ⟨H11, hp1.1⟩, hp8.1⟩, hn2⟩, hsc1.1,
      hn2⟩, ?_⟩
  have hx1 : P.pow e j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : P.pow x j ≠ 0 := (L.pow_ne H11)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x j = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow e j = X4 at *
  generalize P.pow (a * X2 + b * (X2 * X3)) p = X5 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_real : rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_complex : rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex .complex

/-- The power shift works at all orders where the written divisions and scale split are valid. -/
def rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction with
    id := "integration.rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:5"
    conditions := [.eq (.var "jn") (.app2 .add (.var "j") (.var "n")),
      .or (.gt (.var "e") (.int 0)) (.int (.var "j")),
      .or (.gt (.var "e") (.int 0)) (.int (.var "n")),
      .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1)) (.int 0),
      .ne (.var "a") (.int 0)] }

private theorem rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.conditions rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.body rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.result rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors, rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "jn" = jn,
      env "p" = p, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, Ho4, Ho5, H2, H6⟩ := hc
  obtain ⟨⟨H12, ⟨H13, H14⟩, H15⟩, H16⟩ := hF
  have H4 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H12)
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := j + n) (r := P.pow x j * P.pow x n) 1 1 0 H13 H16
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hsd1 := S.scale (e) (x) _ Ho4.symm H4 H13
  have hsc1 := L.alg.mul_base _ _ _ Ho4.symm hsd1 H13
  have hp2 := L.shift (v := e) (e := j + -1 * 1) (r := P.pow e j * e⁻¹) 1 (-1) hsc1.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := e * x) (e := m + -1 * j + 1) (r := P.pow (e * x) m * (P.pow e j
      * P.pow x j)⁻¹ * (e * x)) 1 (-1) 1 H12 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hsd2 := S.scale (e) (x) _ Ho5.symm H4 H16
  have hsc2 := L.alg.mul_base _ _ _ Ho5.symm hsd2 H16
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := e * x) (e := m + -1 * j + 1 + -1) (r := P.pow (e * x) m * (P.pow e j
      * P.pow x j)⁻¹) 1 (-1) 0 H12 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp5 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := j + n + -1) (r := P.pow x j * P.pow x n
      * x⁻¹) 1 1 (-1) H13 H16
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (v := e * x) (e := m + n) (r := P.pow (e * x) m * (P.pow e n
      * P.pow x n)) 1 1 0 H12 hsd2
      rfl (by push_cast; ring) (by rw [hsc2.2]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H15 ⊢
  have hp8 := L.shift (v := a * P.pow x j + b * (P.pow x j
      * P.pow x n)) (e := p + 1) (r := P.pow (a * P.pow x j + b * (P.pow x j * P.pow x n)) p * (a
      * P.pow x j + b * (P.pow x j * P.pow x n))) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a * P.pow x j + b * (P.pow x j
      * P.pow x n)) (e := p + 1 + -1) (r := P.pow (a * P.pow x j + b * (P.pow x j
      * P.pow x n)) p) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2]
  refine ⟨⟨hp7.1, ⟨H13, hp1.1⟩, H15⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, ⟨H13, hp1.1⟩, hp8.1⟩,
      mul_ne_zero (H6) (H2)⟩, hsc2.1, mul_ne_zero (mul_ne_zero (H6) ((L.pow_ne hsc2.1))) (H2)⟩, ?_⟩
  have hx1 : P.pow e j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : P.pow e n ≠ 0 := (L.pow_ne hsc2.1)
  have hx3 : P.pow x j ≠ 0 := (L.pow_ne H13)
  have hx4 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x j = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow e j = X4 at *
  generalize P.pow e n = X5 at *
  generalize P.pow (a * X2 + b * (X2 * X3)) p = X6 at *
  generalize eD1 : m + j * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_real : rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_complex : rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex .complex

/-- The power shift works at all orders where the written divisions and scale split are valid. -/
def rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction with
    id := "integration.rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:6"
    conditions := [.eq (.var "jn") (.app2 .add (.var "j") (.var "n")),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.var "p") (.app2 .add (.var "j") (.var "n")))) (.int 1)) (.int 0),
      .or (.gt (.var "e") (.int 0)) (.int (.var "j")),
      .ne (.var "b") (.int 0)] }

private theorem rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.conditions rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.body rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.result rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors, rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "jn" = jn,
      env "p" = p, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, H2, Ho2, H7⟩ := hc
  obtain ⟨⟨H12, ⟨H13, H14⟩, H15⟩, H16⟩ := hF
  have H3 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H12)
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := j + n) (r := P.pow x j * P.pow x n) 1 1 0 H13 H16
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hsd1 := S.scale (e) (x) _ Ho2.symm H3 H13
  have hsc1 := L.alg.mul_base _ _ _ Ho2.symm hsd1 H13
  have hp2 := L.shift (v := e) (e := j + -1 * 1) (r := P.pow e j * e⁻¹) 1 (-1) hsc1.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := e * x) (e := m + -1 * j + 1) (r := P.pow (e * x) m * (P.pow e j
      * P.pow x j)⁻¹ * (e * x)) 1 (-1) 1 H12 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := e * x) (e := m + -1 * j + 1 + -1) (r := P.pow (e * x) m * (P.pow e j
      * P.pow x j)⁻¹) 1 (-1) 0 H12 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp5 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := j + n + -1) (r := P.pow x j * P.pow x n
      * x⁻¹) 1 1 (-1) H13 H16
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H15 ⊢
  have hp7 := L.shift (v := a * P.pow x j + b * (P.pow x j
      * P.pow x n)) (e := p + 1) (r := P.pow (a * P.pow x j + b * (P.pow x j * P.pow x n)) p * (a
      * P.pow x j + b * (P.pow x j * P.pow x n))) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a * P.pow x j + b * (P.pow x j
      * P.pow x n)) (e := p + 1 + -1) (r := P.pow (a * P.pow x j + b * (P.pow x j
      * P.pow x n)) p) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2]
  refine ⟨⟨H12, ⟨H13, hp1.1⟩, H15⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, ⟨H13, hp1.1⟩, hp7.1⟩,
      mul_ne_zero (H7) (H2)⟩, mul_ne_zero (H7) (H2)⟩, ?_⟩
  have hx1 : P.pow e j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : P.pow x j ≠ 0 := (L.pow_ne H13)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x j = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow e j = X4 at *
  generalize P.pow (a * X2 + b * (X2 * X3)) p = X5 at *
  generalize eD1 : m + n + p * (j + n) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_real : rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_complex : rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
