module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules002To046
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Cosecant recurrences for affine powers, on the domain of the written result. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #6: retain the written domain without the recurrence-selection tests. -/
def rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction with
  id := "integration.rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1)) (.int 0)] }

theorem rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.body rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.result rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors, rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, hq2, H3, hn1⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have H2 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hq2
    exact L.pow.ne_zero _ _ H8 (by simp [ha, hb])
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  have H4 : -(a * d) / b ≠ 0 := by
    intro h
    have ha : a ≠ 0 := by
      intro h0
      exact H2 (by simpa [h0] using hq2)
    have hd : d = 0 := (mul_eq_zero.mp (neg_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right H2))).resolve_left ha
    exact L.pow.ne_zero _ _ H10 (by simp [hd])
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))) 1 H8
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))) (hn1)
  refine ⟨⟨⟨H9, hr1⟩, H9, hp3.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H9, H10⟩, ⟨H9, hr1⟩,
      hn2⟩, H4⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ =>
      (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((2 * P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a ^ 2 *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H7)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub (((-1) * 2 * P.pow (-(a * d) / b + d * I.fn .csc
      (e + f * x)) n * b * I.fn .csc (e + f * x)) / I.root (a + b * I.fn .csc (e + f * x)) 2) hs1 ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * I.fn .csc
      (e + f * x) ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) hq2 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx3 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  have ha : a ≠ 0 := by
    intro h
    have hb : b = 0 := by simpa [h] using hq2
    exact H2 hb
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- #7: retain the written domain without the recurrence-selection tests. -/
def rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction with
  id := "integration.rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1)) (.int 0)] }

theorem rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.body rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.result rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors, rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, H3, hn1⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have H2 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hq2
    exact L.pow.ne_zero _ _ H8 (by simp [ha, hb])
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))) 1 H8
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))) (hn1)
  refine ⟨⟨⟨H9, hr1⟩, H9, H10⟩, ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H9, H10⟩, ⟨H9, hr1⟩, hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) * (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H7)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * b * I.fn .csc (e + f * x))) / I.root (a + b * I.fn .csc (e + f * x)) 2) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * I.fn .csc (e + f * x) ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) * (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) hq2 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx3 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) * (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- #8: retain the written domain without the recurrence-selection tests. -/
def rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction with
  id := "integration.rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1)) (.int 0)] }

theorem rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.body rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.result rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors, rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, hq2, H3, hn1⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 2 (by decide) (by norm_num))
  have H2 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hq2
    exact L.pow.ne_zero _ _ H8 (by simp [ha, hb])
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  have H4 : -(a * d) / b ≠ 0 := by
    intro h
    have ha : a ≠ 0 := by
      intro h0
      exact H2 (by simpa [h0] using hq2)
    have hd : d = 0 := (mul_eq_zero.mp (neg_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right H2))).resolve_left ha
    exact L.pow.ne_zero _ _ H10 (by simp [hd])
  have hr1 := L.root_of_half _ _ 3 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.fn .csc (e + f * x)) (e := 5 * 2⁻¹) (r := I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)) ^ 2) 2 H8
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + 2) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x)) ^ 2) 1 2 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))) (hn1)
  refine ⟨⟨⟨H9, hr1⟩, H9, hp3.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H9, H10⟩, ⟨H9, hr1⟩,
      hn2⟩, pow_ne_zero _ (H4)⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ =>
      (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((4 * P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a ^ 3 *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H7)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub (((-1) * 4 * P.pow (-(a * d) / b + d * I.fn .csc
      (e + f * x)) n * a * b * I.fn .csc (e + f * x)) / I.root (a + b * I.fn .csc
      (e + f * x)) 2) hs1 ?_
  refine eq_of_eq_add_mul_sub ((4 * P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a * I.fn .csc
      (e + f * x) ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) hq2 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx3 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  have ha : a ≠ 0 := by
    intro h
    have hb : b = 0 := by simpa [h] using hq2
    exact H2 hb
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
