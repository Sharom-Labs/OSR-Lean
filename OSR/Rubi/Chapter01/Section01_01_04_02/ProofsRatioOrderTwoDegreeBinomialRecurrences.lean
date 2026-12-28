module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_02.StatedRules001To018
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerSuccSubstitution
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Two-degree binomial recurrences with their written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence uses the displayed divisors and the indicated exponent shift. -/
def rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:3"
    conditions := [.ne (.var "n") (.var "j"),
      .int (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))) (.int (-1)))),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
      .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
      .ne (.var "a") (.int 0)] }

private theorem rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨H1, ⟨H2, k1, hi1⟩, Ho3, Ho4, H6⟩ := hc
  have hz := (mul_inv_eq_iff_eq_mul₀ ‹¬n + -1 * j = 0›).1 hi1
  obtain rfl : m = -(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1 := by linear_combination hz
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have H4 : c ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H10)
  have hsd1 := S.scale (c) (x) _ Ho4 H4 H11
  have hsc1 := L.alg.mul_base _ _ _ Ho4 hsd1 H11
  have hp1 := L.shift (v := c) (e := j + -1 * 1) (r := P.pow c j * c⁻¹) 1 (-1) hsc1.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := -(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1 + -1
      * j + 1) (r := P.pow (c * x) (-(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1)
      * (P.pow c j * P.pow x j)⁻¹ * (c * x)) 1 (-1) 1 H10 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := -(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1 + -1
      * j + 1 + -1) (r := P.pow (c * x) (-(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1)
      * (P.pow c j * P.pow x j)⁻¹) 1 (-1) 0 H10 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp4 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := -(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1 + -1
      * j) (r := P.pow (c * x) (-(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1) * (P.pow c j
      * P.pow x j)⁻¹) 1 (-1) 0 H10 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2]
  have hn1 : j - n ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn2 : p + 1 ≠ 0 := Ho3
  have hn3 : a * (n + -1 * j) * (p + 1) ≠ 0 := by
    rw [show a * (n + -1 * j) * (p + 1) = (-1) * (j - n) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H6)) (hn2)
  refine ⟨⟨hp6.1, ⟨H11, H12⟩, hp7.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, ⟨H11, H12⟩, hp7.1⟩, hn3⟩, hsc1.1, hn3⟩, ?_⟩
  have hx1 : P.pow c j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : P.pow x j ≠ 0 := (L.pow_ne H11)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : n + -1 * j ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x j = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (c * x) (-(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1) = X3 at *
  generalize P.pow c j = X4 at *
  generalize P.pow (a * X1 + b * X2) p = X5 at *
  generalize eD1 : n + -1 * j = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex .complex

/-- The recurrence uses the displayed divisors and the indicated exponent shift. -/
def rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:4"
    conditions := [.ne (.var "n") (.var "j"),
      .int (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))) (.int (-1)))),
      .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1)) (.int 0),
      .or (.int (.var "j")) (.gt (.var "c") (.int 0)),
      .or (.int (.var "n")) (.gt (.var "c") (.int 0)),
      .ne (.var "a") (.int 0)] }

private theorem rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨H1, ⟨H2, k1, hi1⟩, H4, Ho3, Ho4, H7⟩ := hc
  have hz := (mul_inv_eq_iff_eq_mul₀ ‹¬n + -1 * j = 0›).1 hi1
  obtain rfl : m = -(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1 := by linear_combination hz
  obtain ⟨H11, ⟨H12, H13⟩, H14⟩ := hF
  have H5 : c ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H11)
  have hsd1 := S.scale (c) (x) _ Ho3 H5 H12
  have hsc1 := L.alg.mul_base _ _ _ Ho3 hsd1 H12
  have hp1 := L.shift (v := c) (e := j + -1 * 1) (r := P.pow c j * c⁻¹) 1 (-1) hsc1.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := -(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1 + -1
      * j + 1) (r := P.pow (c * x) (-(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1)
      * (P.pow c j * P.pow x j)⁻¹ * (c * x)) 1 (-1) 1 H11 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hsd2 := S.scale (c) (x) _ Ho4 H5 H13
  have hsc2 := L.alg.mul_base _ _ _ Ho4 hsd2 H13
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := c) (e := n + -1 * j) (r := P.pow c n
      * (P.pow c j)⁻¹) 1 (-1) 0 hsc2.1 hsc1.1
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := -(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1 + -1
      * j + 1 + -1) (r := P.pow (c * x) (-(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1)
      * (P.pow c j * P.pow x j)⁻¹) 1 (-1) 0 H11 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp5 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := -(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1 + -1
      * j) (r := P.pow (c * x) (-(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1) * (P.pow c j
      * P.pow x j)⁻¹) 1 (-1) 0 H11 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp8 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := -(j * (k1 : 𝕜)) + j - n * p + n
      * (k1 : 𝕜) - n - 1 + n + -1 * j) (r := P.pow c n * P.pow x n * (P.pow (c * x) (-(j
      * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1) * (P.pow c j * P.pow x j)⁻¹)) 1 1 0 hsd2 hp7.1
      rfl (by push_cast; ring) (by rw [hsc2.2, hp7.2]; simp only [zpow_ofNat, pow_zero, pow_one,
          mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp8.2]
  have hp9 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp9.2, hp10.2]
  refine ⟨⟨hp8.1, ⟨H12, H13⟩, H14⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, ⟨H12, H13⟩, hp9.1⟩, mul_ne_zero (H7) (H4)⟩,
      hp3.1, mul_ne_zero (mul_ne_zero (H7) (mul_ne_zero ((L.pow_ne hsc2.1)) (inv_ne_zero
          ((L.pow_ne hsc1.1))))) (H4)⟩, ?_⟩
  have hx1 : P.pow c j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : P.pow c n ≠ 0 := (L.pow_ne hsc2.1)
  have hx3 : P.pow x j ≠ 0 := (L.pow_ne H12)
  have hx4 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize P.pow x j = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (c * x) (-(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1) = X3 at *
  generalize P.pow c j = X4 at *
  generalize P.pow c n = X5 at *
  generalize P.pow (a * X1 + b * X2) p = X6 at *
  generalize eD1 : -(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1 + j * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex .complex

/-- Substitute `y = x ^ n` when the written exponent ratio is integral. -/
def rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio : CalculusRule :=
  { rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution with
    id := "integration.rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:1"
    conditions := [.int (.app2 .mul (.var "j") (.pow (.var "n") (.int (-1)))),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
      .ne (.var "n") (.int 0)] }

private theorem rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio.x rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio.conditions rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio.body rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio.result
      rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio.integrals rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 2) rfl)))
    fun env hc hn v hv => .mul_of_left_is_factor (fun _ => evalWithPowers_pow_eq_pow_sub_one (hc _ (List.mem_of_getElem? (i := 1)
    rfl))) (.pow (.app2 _ (.app2 _ (.var rfl) (.pow_eq_pow_div_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i :=
    0) rfl)) hn)) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))

theorem rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio .real :=
  rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitutionWithPowerRatio_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end OSR.Rubi
