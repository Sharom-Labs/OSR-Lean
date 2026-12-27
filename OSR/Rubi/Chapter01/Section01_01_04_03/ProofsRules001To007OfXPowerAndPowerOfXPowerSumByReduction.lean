module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_03.StatedRules001To007
public import OSR.Toolkit.ReductionScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.PowerSuccSubstitution
import OSR.Toolkit.RealLinePowerLaws
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_04_03Rule001XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_04_03Rule001XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution.x rubi01_01_04_03Rule001XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution.conditions rubi01_01_04_03Rule001XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution.body rubi01_01_04_03Rule001XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution.result
      rubi01_01_04_03Rule001XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution.integrals rubi01_01_04_03Rule001XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 13) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i :=
    4) rfl)) hn) (.pow (.app2 _ (.app2 _ (.var rfl) (.pow_eq_pow_div_of_power_substitution K A hv (hc _ (List.mem_of_getElem?
    (i := 2) rfl)) hn)) (.app2 _ (.var rfl) (.pow_eq_pow_div_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 3)
    rfl)) hn))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))

theorem rubi01_01_04_03Rule001XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_04_03Rule001XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution .real :=
  rubi01_01_04_03Rule001XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_04_03Rule001XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_04_03Rule001XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_04_03Rule001XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_04_03Rule007XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_04_03Rule007XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution.x rubi01_01_04_03Rule007XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution.conditions rubi01_01_04_03Rule007XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution.body rubi01_01_04_03Rule007XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution.result
      rubi01_01_04_03Rule007XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution.integrals rubi01_01_04_03Rule007XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => add_one_ne_zero_of_ne_neg_one_condition (hc _
  (List.mem_of_getElem? (i := 4) rfl)))
    fun env hc v hv => .mul_right (.mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.app2 _
    (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_multiple_of_succ_of_ratio_int (K.int_over_succ (hc _ (List.mem_of_getElem? (i :=
    5) rfl))) (hc _ (List.mem_of_getElem? (i := 2) rfl))) trivial rfl)) (.app2 _ (.var rfl)
    (.power_of_succ_power_substitution K A hv (K.int_multiple_of_succ_of_ratio_int (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 5) rfl)))
    (hc _ (List.mem_of_getElem? (i := 3) rfl))) trivial rfl))) (.var rfl) (by decide))) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _
    (List.mem_of_getElem? (i := 5) rfl))) trivial rfl))) (.var rfl) (by decide))

theorem rubi01_01_04_03Rule007XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_04_03Rule007XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution .real :=
  rubi01_01_04_03Rule007XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_04_03Rule007XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_04_03Rule007XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_04_03Rule007XPowerTimesPowerOfXPowerSumTimesBinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction.conditions rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction.body rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction.result rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "jn" = jn,
      env "p" = p, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, Ho1, H1, Ho2, Hg1, Ho3, Ho4, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, ⟨H11, H12⟩, H13⟩, H14⟩ := hF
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
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : a * b * n * (p + 1) ≠ 0 := by
    rw [show a * b * n * (p + 1) = a * b * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) (H9)) (hn1)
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

theorem rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_real : rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction.HoldsForAllExponents .real := rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_complex : rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_03Rule004XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_of_laws InterpretationLaws.complex .complex
    .complex

theorem rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction.conditions rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction.body rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction.result rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "jn" = jn,
      env "p" = p, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, Ho1, H1, Hg1, -, -, Ho2, Ho3, Ho4, Ho5, H2, H3, H4, H5, H6, H7, H8, H9, H10,
      H11⟩ := hc
  obtain ⟨⟨H12, ⟨H13, H14⟩, H15⟩, H16⟩ := hF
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

theorem rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_real : rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction.HoldsForAllExponents .real := rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_complex : rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_03Rule005XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction.conditions rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction.body rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction.result rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "jn" = jn,
      env "p" = p, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, Ho1, H1, H2, Ho2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, ⟨H13, H14⟩, H15⟩, H16⟩ := hF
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

theorem rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_real : rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction.HoldsForAllExponents .real := rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_complex : rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_03Rule006XPowerTimesPowerOfXPowerSumTimesBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm_reduction_of_laws (L : InterpretationLaws I P) (A : PowerLaws I P) :
    ReductionHoldsForAllExponents I P "x"
      rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm.conditions
      rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm.body
      rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm.result
      rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm] at hc hF ⊢
  read_derived at hc hF ⊢
  simp only [assignmentWithIntegrals, Function.update_self,
    Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "j" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
    Function.update_of_ne (by decide : "p" ≠ "x"), mul_one, neg_one_mul]
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "j" = j, env "jn" = jn, env "m" = m, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨rfl, _, _, hcoef, hscale, hm, he, _, ha, _, _, _, _, _, _⟩ := hc
  obtain ⟨⟨hex, ⟨hj, hjn⟩, hp⟩, hn⟩ := hF
  have hu := L.pow.ne_zero _ _ hp
  have hx := L.pow.ne_zero _ _ hj
  have heX := L.pow.ne_zero _ _ hex
  have hj1 : P.powDefined x (j + -1) := by simpa using L.pow.shift_defined x j (-1) hj
  have hpos : (∃ k : ℤ, (-1 : 𝕜) * (j + -1) = k) ∨ I.lt 0 e := by
    rcases hscale with he | ⟨k, hk⟩
    · exact .inr he
    · exact .inl ⟨1 - k, by rw [hk]; push_cast; ring⟩
  have K := L.pow.scaled (k := -1) (r := j + -1) A hex hj1 (by simpa using hpos)
  have heJ : P.powDefined e (j + -1) := by
    rcases hscale with h | ⟨k, hk⟩
    · exact A.pos_defined _ _ h
    · simpa [hk, sub_eq_add_neg] using L.pow.int_defined e (k - 1) he
  have hpowE : P.pow e (-(j + -1)) = (P.pow e (j + -1))⁻¹ := by
    simpa using A.pow_mul_int e (j + -1) (-1) heJ
  have hkexp : m + (-1 : 𝕜) * (j + -1) = m + -j + 1 := by ring
  have hprod := K.2.2.2
  push_cast at hprod
  rw [hkexp, neg_one_mul, hpowE, zpow_neg_one, L.pow_sub_one hx, mul_inv] at hprod
  have hD : P.powDefined (e * x) (m + -j + 1) := by
    have := K.2.2.1
    push_cast at this
    rwa [hkexp] at this
  have hU1 := L.pow.shift_defined _ p 1 hp
  refine ⟨⟨⟨⟨heJ, hD⟩, ⟨⟨hj, hjn⟩, by simpa using hU1⟩⟩, mul_ne_zero ha hm⟩, ?_⟩
  simp only [show p + 1 + -1 = p by ring]
  simp only [L.pow_sub_one heX, L.pow_sub_one hx, hprod, inv_inv, L.pow_add_one hu]
  simp only [A.pow_add x j n hj hn]
  have hpE := A.pow_ne _ _ heJ
  have hpJ := A.pow_ne _ _ hj
  generalize P.pow e (j + -1) = E at hpE ⊢
  generalize P.pow x j = J at hpJ ⊢
  generalize P.pow x n = N
  generalize P.pow (e * x) m = M
  generalize P.pow (a * J + b * (J * N)) p = V
  field_simp
  linear_combination -(M * V * N) * hcoef

private theorem rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm_holds_of_laws (L : InterpretationLaws I P)
    (hs : ∀ e x q, I.lt 0 e → P.powDefined x q → P.powDefined (e * x) q) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm.conditions
      rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm.body rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm.result := by
  have A : PowerLaws I P := {
    pow_ne := L.alg.ne_zero
    defined_mul_int := fun u p k h => (L.alg.mul_int u p k h).1
    pow_mul_int := fun u p k h => (L.alg.mul_int u p k h).2
    defined_add := fun u p q hp hq => (L.alg.add u p q hp hq).1
    pow_add := fun u p q hp hq => (L.alg.add u p q hp hq).2
    pos_defined := fun e q he => L.root_pow e q (L.root_of_pos e he).1 (L.root_of_pos e he).2
    pos_mul_defined := hs
    pos_mul_pow := fun e x q he hx => (L.alg.mul_base e x q (.inr he) (hs e x q he hx) hx).2 }
  intro env hc t hF
  have h := (rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm_reduction_of_laws L A env hc t hF).2 (fun _ _ => 0) (by simp [rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm])
  simpa only [rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm, List.map_nil, assignmentWithIntegralValues, List.not_mem_nil, ite_false] using h

/-- Instance: `a=b=c=e=j=n=m=1`, `jn=2`, `p=1/2`, `d=8/5`, at `x=1`. -/
theorem rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm_holds_real :
    rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm.HoldsForAllExponents .real :=
  rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm_holds_of_laws InterpretationLaws.real powDefined_pos_mul_real

/-- Instance: `a=b=c=e=j=n=m=1`, `jn=2`, `p=1/2`, `d=8/5`, at `x=1`. -/
theorem rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm_holds_complex :
    rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm_holds_of_laws InterpretationLaws.complex powDefined_pos_mul_complex

end

end OSR.Rubi
