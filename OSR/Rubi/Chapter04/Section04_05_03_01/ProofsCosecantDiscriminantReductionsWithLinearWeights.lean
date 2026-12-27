module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules020To033OfLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules034To046WithPowersOfLinearInCsc
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Linear-weight cosecant reductions without the rule-selection tests. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #32: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction with
  id := "integration.rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.body rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H2, H5, hn1⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have Hd : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H13)
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1 + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1 (-2) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : f * (m + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (a ^ 2 + -1 * b ^ 2) = (m + 1) * f * (a - b) * (a + b) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H5)) (hn2)) (hn3)
  have hn5 : (m + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show (m + 1) * (a ^ 2 + -1 * b ^ 2) = (m + 1) * (a - b) * (a + b) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) (hn3)
  refine ⟨⟨⟨⟨H14, hp1.1⟩, H14, hp2.1⟩, H14, H14⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H10)), H14,
      hp1.1⟩, H14, hp2.1⟩, hn4⟩, hn5⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _
      (L.fn.csc_ne _ H10)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * (-(A * b) + B * a) * (a * n + b * I.fn .csc (e + f * x) * m + b * I.fn .csc
      (e + f * x) * n + b * I.fn .csc (e + f * x)))) / (I.fn .csc (e + f * x) * (m + 1) * (a - b) *
      (a + b))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H10)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H10)
  have hn6 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : a - b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : a + b ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : a ^ 2 + -1 * b ^ 2 = D2 at *
  generalize eD3 : a - b = D3 at *
  generalize eD4 : a + b = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_03_01Rule032PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- #35: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction with
  id := "integration.rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.body rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H2, H3, H5, hn1⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have Hd : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H13)
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1 + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : a * f * (m + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show a * f * (m + 1) * (a ^ 2 + -1 * b ^ 2) = (m + 1) * a * f * (a - b) * (a + b) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H3)) (H5)) (hn2)) (hn3)
  have hn5 : a * (m + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show a * (m + 1) * (a ^ 2 + -1 * b ^ 2) = (m + 1) * a * (a - b) * (a + b) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H3)) (hn2)) (hn3)
  refine ⟨⟨⟨⟨H14, hp1.1⟩, H14, H13⟩, H14, H14⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H10)), H14,
      hp1.1⟩, H14, H13⟩, hn4⟩, hn5⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _
      (L.fn.csc_ne _ H10)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * b * (-(A * b) + B * a) * (a * n + a + b * I.fn .csc
      (e + f * x) * m + b * I.fn .csc (e + f * x) * n + 2 * b * I.fn .csc (e + f * x))) / (a *
      (m + 1) * (a - b) * (a + b))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H10)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H10)
  have hn6 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : a - b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : a + b ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : a ^ 2 + -1 * b ^ 2 = D2 at *
  generalize eD3 : a - b = D3 at *
  generalize eD4 : a + b = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- #36: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction with
  id := "integration.rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.var "n")) (.int 0)] }

theorem rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.body rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H5, hn1⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have Hd : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H13)
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1 (-2) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1 * 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : f * (m + n) ≠ 0 := by
    rw [show f * (m + n) = f * (m + n) by ring]
    exact mul_ne_zero (H5) (hn1)
  have hn3 : m + n ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨H14, hp4.1⟩, H14, hp1.1⟩, H14, H14⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H10)), H14,
      H11⟩, H14, hp1.1⟩, hn2⟩, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _
      (L.fn.csc_ne _ H10)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * B * (a * n + b * I.fn .csc (e + f * x) * m + b * I.fn .csc
      (e + f * x) * n)) / (I.fn .csc (e + f * x) * (m + n) * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H10)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H10)
  have hx2 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- #37: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction with
  id := "integration.rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.body rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H5, hn1⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have H7 : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H13)
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1 * 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + 1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))) 1 1 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : f * n ≠ 0 := by
    rw [show f * n = f * n by ring]
    exact mul_ne_zero (H5) (hn1)
  have hn3 : d * n ≠ 0 := by
    rw [show d * n = d * n by ring]
    exact mul_ne_zero (H7) (hn1)
  refine ⟨⟨⟨⟨H14, hp3.1⟩, H14, hp4.1⟩, H14, H14⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H10)), H14,
      H11⟩, H14, H13⟩, hn2⟩, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _
      (L.fn.csc_ne _ H10)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(A * P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * (a * n + a + b * I.fn .csc (e + f * x) * m + b * I.fn .csc
      (e + f * x) * n + b * I.fn .csc (e + f * x)))) / (n * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H10)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H10)
  have hx2 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
