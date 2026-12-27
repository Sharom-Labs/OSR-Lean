module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_02.StatedRules001To018
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.PowerSuccSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution.x rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution.conditions rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution.body rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution.result
      rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution.integrals rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 8) rfl)))
    fun env hc hn v hv => .mul_of_left_is_factor (fun _ => evalWithPowers_pow_eq_pow_sub_one (hc _ (List.mem_of_getElem? (i := 3)
    rfl))) (.pow (.app2 _ (.app2 _ (.var rfl) (.pow_eq_pow_div_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i :=
    2) rfl)) hn)) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))

theorem rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution .real :=
  rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_04_02Rule001XPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution.x rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution.conditions rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution.body rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution.result
      rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution.integrals rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 9) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 3) rfl)) hn)
    (.pow (.app2 _ (.app2 _ (.var rfl) (.pow_eq_pow_div_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 2)
    rfl)) hn)) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))

theorem rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution .real :=
  rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_04_02Rule006XPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution.x rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution.conditions rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution.body rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution.result
      rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution.integrals rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => add_one_ne_zero_of_ne_neg_one_condition (hc _
  (List.mem_of_getElem? (i := 3) rfl)))
    fun env hc v hv => .mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.app2 _ (.var rfl)
    (.power_of_succ_power_substitution K A hv (K.int_multiple_of_succ_of_ratio_int (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 4) rfl)))
    (hc _ (List.mem_of_getElem? (i := 2) rfl))) trivial rfl)) (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A
    hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 4) rfl))) trivial rfl))) (.var rfl) (by
    decide))

theorem rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution .real :=
  rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_04_02Rule014XPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction.body rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction.result rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨Ho1, H1, ⟨H2, k1, hi1⟩, ⟨H3, Ho2⟩, Ho3, Ho4, H4, H5, H6, H7, H8, H9⟩ := hc
  have hz := (mul_inv_eq_iff_eq_mul₀ ‹¬n + -1 * j = 0›).1 hi1
  obtain rfl : m = -(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1 := by linear_combination hz
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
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
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho3 Ho3
      (by push_cast; linear_combination -h)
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

theorem rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_02Rule003XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex
    .complex

theorem rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction.body rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction.result rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨Ho1, H1, ⟨H2, k1, hi1⟩, ⟨H3, Ho2⟩, H4, Ho3, Ho4, H5, H6, H7, H8, H9, H10⟩ := hc
  have hz := (mul_inv_eq_iff_eq_mul₀ ‹¬n + -1 * j = 0›).1 hi1
  obtain rfl : m = -(j * (k1 : 𝕜)) + j - n * p + n * (k1 : 𝕜) - n - 1 := by linear_combination hz
  obtain ⟨H11, ⟨H12, H13⟩, H14⟩ := hF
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

theorem rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_02Rule004XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction.body rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction.result rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨Ho1, Hg1, Ho2, Ho3, Ho4, Hg2, Ho5, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hsd1 := S.scale (c) (x) _ Ho3 H1 H8
  have hsc1 := L.alg.mul_base _ _ _ Ho3 hsd1 H8
  have hsd2 := S.scale (c) (x) _ Ho4 H1 H9
  have hsc2 := L.alg.mul_base _ _ _ Ho4 hsd2 H9
  have hp2 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + n) (r := P.pow (c * x) m * (P.pow c n
      * P.pow x n)) 1 1 0 H7 hsd2
      rfl (by push_cast; ring) (by rw [hsc2.2]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + -1 * 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp6.2, hp7.2]
  have hn1 : j * p + m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho5 Ho5
      (by push_cast; linear_combination -h)
  have hn2 : c * (m + j * p + 1) ≠ 0 := by
    rw [show c * (m + j * p + 1) = c * (j * p + m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  have hn3 : P.pow c n * (m + j * p + 1) ≠ 0 := by
    rw [show P.pow c n * (m + j * p + 1) = P.pow c n * (j * p + m + 1) by ring]
    exact mul_ne_zero ((L.pow_ne hsc2.1)) (hn1)
  refine ⟨⟨hp5.1, ⟨H8, H9⟩, hp7.1⟩, ⟨⟨⟨hp1.1, ⟨H8, H9⟩, H10⟩, hn2⟩, hsc2.1, hn3⟩, ?_⟩
  have hx1 : P.pow c n ≠ 0 := (L.pow_ne hsc2.1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx3 : a * P.pow x j + b * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : m + j * p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow x j = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow c j = X4 at *
  generalize P.pow c n = X5 at *
  generalize P.pow (a * X2 + b * X3) p = X6 at *
  generalize eD1 : a * X2 + b * X3 = D1 at *
  generalize eD2 : m + j * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_02Rule008XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex
    .complex

theorem rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction.body rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction.result rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨Ho1, Hg1, Ho2, Ho3, Ho4, Hg2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hsd1 := S.scale (c) (x) _ Ho3 H2 H9
  have hsc1 := L.alg.mul_base _ _ _ Ho3 hsd1 H9
  have hp2 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + j) (r := P.pow (c * x) m * (P.pow c j
      * P.pow x j)) 1 1 0 H8 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + -1 * 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp6.2, hp7.2]
  refine ⟨⟨hp5.1, ⟨H9, H10⟩, hp7.1⟩, ⟨⟨⟨hp1.1, ⟨H9, H10⟩, H11⟩, mul_ne_zero (H2) (H1)⟩, hsc1.1,
      mul_ne_zero ((L.pow_ne hsc1.1)) (H1)⟩, ?_⟩
  have hx1 : P.pow c j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a * P.pow x j + b * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow x j = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow c j = X4 at *
  generalize P.pow (a * X2 + b * X3) p = X5 at *
  generalize eD1 : a * X2 + b * X3 = D1 at *
  generalize eD2 : m + n * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_02Rule009XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction.body rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction.result rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨Ho1, Hg1, Ho2, Ho3, Ho4, Ho5, Ho6, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hsd1 := S.scale (c) (x) _ Ho3 H1 H8
  have hsc1 := L.alg.mul_base _ _ _ Ho3 hsd1 H8
  have hsd2 := S.scale (c) (x) _ Ho4 H1 H9
  have hsc2 := L.alg.mul_base _ _ _ Ho4 hsd2 H9
  have hp1 := L.shift (v := c) (e := n + -1 * 1) (r := P.pow c n * c⁻¹) 1 (-1) hsc2.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1 * n + 1) (r := P.pow (c * x) m * (P.pow c n
      * P.pow x n)⁻¹ * (c * x)) 1 (-1) 1 H7 hsd2
      rfl (by push_cast; ring) (by rw [hsc2.2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1 * n + 1 + -1) (r := P.pow (c * x) m * (P.pow c n
      * P.pow x n)⁻¹) 1 (-1) 0 H7 hsd2
      rfl (by push_cast; ring) (by rw [hsc2.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp4 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := m + -1 * n) (r := P.pow (c * x) m * (P.pow c n
      * P.pow x n)⁻¹) 1 (-1) 0 H7 hsd2
      rfl (by push_cast; ring) (by rw [hsc2.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2]
  have hn1 : j - n ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho5 Ho5
      (by push_cast; linear_combination -h)
  have hn3 : b * (n + -1 * j) * (p + 1) ≠ 0 := by
    rw [show b * (n + -1 * j) * (p + 1) = (-1) * (j - n) * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H5)) (hn2)
  refine ⟨⟨hp6.1, ⟨H8, H9⟩, hp7.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, ⟨H8, H9⟩, hp7.1⟩, hn3⟩, hsc2.1, hn3⟩, ?_⟩
  have hx1 : P.pow c n ≠ 0 := (L.pow_ne hsc2.1)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : n + -1 * j ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow x j = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow c j = X4 at *
  generalize P.pow c n = X5 at *
  generalize P.pow (a * X2 + b * X3) p = X6 at *
  generalize eD1 : n + -1 * j = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_04_02Rule010XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction.body rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction.result rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨Ho1, Hg1, Ho2, Ho3, Ho4, Ho5, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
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
  have hn1 : j - n ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho5 Ho5
      (by push_cast; linear_combination -h)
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

theorem rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_04_02Rule011XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction.body rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction.result rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨Ho1, Hg1, Ho2, Ho3, Ho4, Hg2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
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

theorem rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_02Rule012XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction.body rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction.result rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨Ho1, Hg1, Ho2, Ho3, Ho4, Ho5, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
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
  have hn1 : j * p + m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho5 Ho5
      (by push_cast; linear_combination -h)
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

theorem rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_04_02Rule013XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction.body rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction.result rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, hq1, Ho1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = ((-1) * 2 * j * (k1 : 𝕜) + j - 2) / 2 := by linear_combination hq1
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := c * x) (e := (((-1) * 2 * j
      * (k1 : 𝕜) + j - 2) / 2) + 1) (r := P.pow (c * x) (((-1) * 2 * j * (k1 : 𝕜) + j - 2) / 2)
      * (c * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hsd1 := S.scale (c) (x) _ Ho1 H2 H10
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H10
  have hp2 := L.shift (v := c * x) (e := (((-1) * 2 * j
      * (k1 : 𝕜) + j - 2) / 2) + 1 + -1) (r := P.pow (c * x) (((-1) * 2 * j
      * (k1 : 𝕜) + j - 2) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := (((-1) * 2 * j
      * (k1 : 𝕜) + j - 2) / 2) + j) (r := P.pow (c * x) (((-1) * 2 * j * (k1 : 𝕜) + j - 2) / 2)
      * (P.pow c j * P.pow x j)) 1 1 0 H9 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hr1 := L.root_of_half _ _ k1 H12 (by ring)
  have hn1 : P.pow x j * a + P.pow x n
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hz1 : (P.pow x j * a + P.pow x n * b) ^ (k1 - 1) = (P.pow x j * a + P.pow x n * b) ^ k1
      * (P.pow x j * a + P.pow x n
      * b)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (a * P.pow x j + b * P.pow x n) ^ (k1 - 1) = (P.pow x j * a + P.pow x n * b) ^ k1
      * (P.pow x j * a + P.pow x n * b)⁻¹ := by
    rw [show a * P.pow x j + b * P.pow x n = (P.pow x j * a + P.pow x n * b) by ring, hz1]
  have hp6 := L.pow_eq_of_half_integer_exponent (v := a * P.pow x j + b
      * P.pow x n) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a * P.pow x j + b * P.pow x n) 2
      * ((P.pow x j * a + P.pow x n * b) ^ k1 * (P.pow x j * a + P.pow x n * b)⁻¹)) (k1 - 1) H12
      (by push_cast; ring) (by rw [hb1])
  have hz2 : (P.pow x j * a + P.pow x n * b) ^ (k1 - 2) = (P.pow x j * a + P.pow x n * b) ^ k1
      * ((P.pow x j * a + P.pow x n
      * b) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (a * P.pow x j + b * P.pow x n) ^ (k1 - 2) = (P.pow x j * a + P.pow x n * b) ^ k1
      * ((P.pow x j * a + P.pow x n * b) ^ 2)⁻¹ := by
    rw [show a * P.pow x j + b * P.pow x n = (P.pow x j * a + P.pow x n * b) by ring, hz2]
  have hp7 := L.pow_eq_of_half_integer_exponent (v := a * P.pow x j + b
      * P.pow x n) (e := (k1 : 𝕜) - 1 / 2 + -1) (r := I.root (a * P.pow x j + b * P.pow x n) 2
      * ((P.pow x j * a + P.pow x n * b) ^ k1 * ((P.pow x j * a + P.pow x n
      * b) ^ 2)⁻¹)) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by rw [hb2])
  have hp8 := L.pow_eq_of_half_integer_exponent (v := a * P.pow x j + b * P.pow x n) (e := (k1 : 𝕜) - 1 / 2 + -1
      * 1) (r := I.root (a * P.pow x j + b * P.pow x n) 2 * ((P.pow x j * a + P.pow x n * b) ^ k1
      * ((P.pow x j * a + P.pow x n
      * b) ^ 2)⁻¹)) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by rw [hb2])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : 2 * (k1 : 𝕜) - 1 ≠ 0 := fun h => H8 (by linear_combination (1 / 2) * h)
  have hn3 : j - n ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn4 : c * ((k1 : 𝕜) - 1 / 2) * (n + -1 * j) ≠ 0 := by
    rw [show c * ((k1 : 𝕜) - 1 / 2) * (n + -1 * j) = (-1 / 2) * (2 * (k1 : 𝕜) - 1) * c
        * (j - n) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H2)) (hn3)
  refine ⟨⟨hp5.1, ⟨H10, H11⟩, hp8.1⟩, ⟨⟨⟨hp1.1, ⟨H10, H11⟩, hp6.1⟩, hn4⟩, hsc1.1,
      (L.pow_ne hsc1.1)⟩, ?_⟩
  have hx1 : P.pow c j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : P.pow x j * a + P.pow x n * b ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : n + -1 * j ≠ 0 := fun h => hn3 (by linear_combination -h)
  generalize P.pow x j = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (c * x) (((-1) * 2 * j * (k1 : 𝕜) + j - 2) / 2) = X3 at *
  generalize P.pow c j = X4 at *
  generalize I.root (a * X1 + b * X2) 2 = X5 at *
  generalize (X1 * a + X2 * b) ^ k1 = X6 at *
  generalize eD1 : X1 * a + X2 * b = D1 at *
  generalize eD2 : (k1 : 𝕜) - 1 / 2 = D2 at *
  generalize eD3 : n + -1 * j = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_02Rule016XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction.conditions rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction.body rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction.result rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, hq1, Ho2, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = ((-1) * 2 * j * (k1 : 𝕜) + j - 2) / 2 := by linear_combination hq1
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have hsd1 := S.scale (c) (x) _ Ho2 H2 H10
  have hsc1 := L.alg.mul_base _ _ _ Ho2 hsd1 H10
  have hp1 := L.shift (v := c) (e := j + -1 * 1) (r := P.pow c j * c⁻¹) 1 (-1) hsc1.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := (((-1) * 2 * j * (k1 : 𝕜) + j - 2) / 2) + -1
      * j + 1) (r := P.pow (c * x) (((-1) * 2 * j * (k1 : 𝕜) + j - 2) / 2) * (P.pow c j
      * P.pow x j)⁻¹ * (c * x)) 1 (-1) 1 H9 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := (((-1) * 2 * j * (k1 : 𝕜) + j - 2) / 2) + -1
      * j + 1 + -1) (r := P.pow (c * x) (((-1) * 2 * j * (k1 : 𝕜) + j - 2) / 2) * (P.pow c j
      * P.pow x j)⁻¹) 1 (-1) 0 H9 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp4 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := c * x) (e := (((-1) * 2 * j * (k1 : 𝕜) + j - 2) / 2) + -1
      * j) (r := P.pow (c * x) (((-1) * 2 * j * (k1 : 𝕜) + j - 2) / 2) * (P.pow c j
      * P.pow x j)⁻¹) 1 (-1) 0 H9 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hr1 := L.root_of_half _ _ k1 H12 (by ring)
  have hn1 : P.pow x j * a + P.pow x n
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hz1 : (P.pow x j * a + P.pow x n * b) ^ (k1 - 1) = (P.pow x j * a + P.pow x n * b) ^ k1
      * (P.pow x j * a + P.pow x n
      * b)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (a * P.pow x j + b * P.pow x n) ^ (k1 - 1) = (P.pow x j * a + P.pow x n * b) ^ k1
      * (P.pow x j * a + P.pow x n * b)⁻¹ := by
    rw [show a * P.pow x j + b * P.pow x n = (P.pow x j * a + P.pow x n * b) by ring, hz1]
  have hp7 := L.pow_eq_of_half_integer_exponent (v := a * P.pow x j + b
      * P.pow x n) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a * P.pow x j + b * P.pow x n) 2
      * ((P.pow x j * a + P.pow x n * b) ^ k1 * (P.pow x j * a + P.pow x n * b)⁻¹)) (k1 - 1) H12
      (by push_cast; ring) (by rw [hb1])
  have hb2 : (a * P.pow x j + b * P.pow x n) ^ k1 = (P.pow x j * a + P.pow x n * b) ^ k1 := by
    rw [show a * P.pow x j + b * P.pow x n = (P.pow x j * a + P.pow x n * b) by ring, ]
  have hp8 := L.pow_eq_of_half_integer_exponent (v := a * P.pow x j + b
      * P.pow x n) (e := (k1 : 𝕜) - 1 / 2 + 1) (r := I.root (a * P.pow x j + b * P.pow x n) 2
      * (P.pow x j * a + P.pow x n * b) ^ k1) k1 (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H12))
      (by ring) (by rw [hb2])
  have hp9 := L.pow_eq_of_half_integer_exponent (v := a * P.pow x j + b
      * P.pow x n) (e := (k1 : 𝕜) - 1 / 2 + 1 + -1) (r := I.root (a * P.pow x j + b
      * P.pow x n) 2 * ((P.pow x j * a + P.pow x n * b) ^ k1 * (P.pow x j * a + P.pow x n
      * b)⁻¹)) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by rw [hb1])
  simp only [hp7.2, hp8.2, hp9.2]
  have hn2 : 2 * (k1 : 𝕜) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k1 + 1 ≠ 0)
  have hn3 : j - n ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn4 : a * (n + -1 * j) * ((k1 : 𝕜) - 1 / 2 + 1) ≠ 0 := by
    rw [show a * (n + -1 * j) * ((k1 : 𝕜) - 1 / 2 + 1) = (-1 / 2) * (2 * (k1 : 𝕜) + 1) * a
        * (j - n) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H4)) (hn3)
  refine ⟨⟨hp6.1, ⟨H10, H11⟩, hp8.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, ⟨H10, H11⟩, hp8.1⟩, hn4⟩, hsc1.1, hn4⟩, ?_⟩
  have hx1 : P.pow c j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : P.pow x j ≠ 0 := (L.pow_ne H10)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : P.pow x j * a + P.pow x n * b ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : n + -1 * j ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn7 : (k1 : 𝕜) - 1 / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) - 1 / 2 + 1 = (1 / 2) * (2 * (k1 : 𝕜) + 1) by (field_simp; ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  generalize P.pow x j = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (c * x) (((-1) * 2 * j * (k1 : 𝕜) + j - 2) / 2) = X3 at *
  generalize P.pow c j = X4 at *
  generalize I.root (a * X1 + b * X2) 2 = X5 at *
  generalize (X1 * a + X2 * b) ^ k1 = X6 at *
  generalize eD1 : X1 * a + X2 * b = D1 at *
  generalize eD2 : n + -1 * j = D2 at *
  generalize eD3 : (k1 : 𝕜) - 1 / 2 + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction_holds_real : rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction_holds_complex : rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_02Rule018XPowerTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
