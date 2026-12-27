module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules001To019WithPowersOfCsc
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules020To033OfLinearInCsc
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.CosecantReduction
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! Linear-weight cosecant reductions without the rule-selection tests. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #5: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReduction with
  id := "integration.rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

theorem rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.body rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m, env "A" = A,
      env "B" = B at *
  obtain ⟨hq1, H3, hn1⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12⟩ := hF
  have H4 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq1
    exact (L.pow.ne_zero _ _ H11) (by simp [ha, hb])
  have H5 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hq1
    exact (L.pow.ne_zero _ _ H11) (by simp [ha, hb])
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : a * f * (2 * m + 1) ≠ 0 := by
    rw [show a * f * (2 * m + 1) = a * f * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H3)) (hn1)
  have hn3 : a * b * (2 * m + 1) ≠ 0 := by
    rw [show a * b * (2 * m + 1) = a * b * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H5)) (hn1)
  refine ⟨⟨H12, H12, hp2.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H9)), H12, H11⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H9)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H12 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * (-(A * b) + B * a) *
      (a + b * I.fn .csc (e + f * x) * m + b * I.fn .csc (e + f * x))) / (a * (2 * m + 1) *
      (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H9)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * I.fn .csc (e + f * x) * m *
      (-(A * b) + B * a)) / (a * b * (2 * m + 1) * (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_03_01Rule005CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- #17: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction with
  id := "integration.rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1)) (.int 0)] }

theorem rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.body rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, hq2, H4, hn1⟩ := hc
  obtain rfl : m = -n - 1 := by linear_combination hq2
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have H2 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq1
    exact (L.pow.ne_zero _ _ H10) (by simp [ha, hb])
  have H3 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hq1
    exact (L.pow.ne_zero _ _ H10) (by simp [ha, hb])
  have Hd : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H12)
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := (-n - 1) + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) (-n - 1) * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := (-n - 1) + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) (-n - 1) * (a + b * I.fn .csc (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : b * f * (2 * (-n - 1) + 1) ≠ 0 := by
    rw [show b * f * (2 * (-n - 1) + 1) = (-1) * b * f * (2 * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (hn1)
  have hn3 : a ^ 2 * (2 * (-n - 1) + 1) ≠ 0 := by
    rw [show a ^ 2 * (2 * (-n - 1) + 1) = (-1) * (2 * n + 1) * a ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨H13, hp3.1⟩, H13, H12⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H9)), H13, H10⟩, H13, H12⟩,
      hn2⟩, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H9)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H13 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H13 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) (-n - 1) * P.pow (d * I.fn .csc
      (e + f * x)) n * a * (n + 1) * (-(A * b) + B * a)) / (b * (2 * n + 1) * (a + b * I.fn .csc
      (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H9)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) (-n - 1) * P.pow (d * I.fn .csc
      (e + f * x)) n * (-(A * a * b * I.fn .csc (e + f * x) ^ 2 * n) - A * a * b * I.fn .csc
      (e + f * x) ^ 2 + B * a ^ 2 * I.fn .csc (e + f * x) ^ 2 * n + B * a ^ 2 * I.fn .csc
      (e + f * x) ^ 2 - B * a ^ 2 * n - 2 * B * a * b * I.fn .csc
      (e + f * x) * n - B * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n)) / (b * (2 * n + 1) * a ^ 2 *
      (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H9)
  have hx2 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : 2 * (-n - 1) + 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  rw [show 2 * n + 1 = -1 * (2 * (-n - 1) + 1) by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize P.pow (a + b * X1) (-n - 1) = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * (-n - 1) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_03_01Rule017PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- #20: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction with
  id := "integration.rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

/-- This formula uses no special-function heads. -/
noncomputable def rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.heads : List HeadSemantics := []

theorem rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.body)
      rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n,
      env "A" = A, env "B" = B at *
  obtain ⟨hq1, H3, H5, hn1⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨⟨H11, H12⟩, H13, H14⟩, H15⟩ := hF
  have H6 : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H14)
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + 1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))) 1 1 H14 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : a * f * n * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show a * f * n * I.root (a + b * I.fn .csc (e + f * x)) 2 = a * f * n * I.root
        (a + b * I.fn .csc (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H5)) (hn1)) ((L.root_ne_zero H12 H10))
  have hn3 : 2 * a * d * n ≠ 0 := by
    rw [show 2 * a * d * n = 2 * a * d * n by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H6)) (hn1)
  refine ⟨⟨⟨H15, H12⟩, H15, hp2.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H9)), H15, H14⟩, ⟨H15, H12⟩,
      hn2⟩, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H9)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H15 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H15 rfl, fun _ => H10⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(A * P.pow (d * I.fn .csc (e + f * x)) n * b ^ 2 *
      (2 * a * n + 2 * a + 2 * b * I.fn .csc (e + f * x) * n + b * I.fn .csc (e + f * x)))) /
      (2 * a * n * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H9)) ?_
  have hs1 := L.root_sq _ H12
  refine eq_of_eq_add_mul_sub ((-(A * P.pow (d * I.fn .csc (e + f * x)) n *
      (2 * a * n - 2 * b * I.fn .csc (e + f * x) * n - b * I.fn .csc (e + f * x)))) /
      (2 * a * n * I.root (a + b * I.fn .csc (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-(A * P.pow (d * I.fn .csc (e + f * x)) n *
      (2 * a * n + 2 * b * I.fn .csc (e + f * x) * n - b * I.fn .csc (e + f * x)))) /
      (2 * a * n * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc
      (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H9)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H12 H10)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.heads rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))⟩,
    ((rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.heads rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))⟩,
    ((rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

/-- #25: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction with
  id := "integration.rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

theorem rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.body rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, H4, hn1⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have H2 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq1
    exact (L.pow.ne_zero _ _ H11) (by simp [ha, hb])
  have H3 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hq1
    exact (L.pow.ne_zero _ _ H11) (by simp [ha, hb])
  have Hd : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H13)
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
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : b * f * (2 * m + 1) ≠ 0 := by
    rw [show b * f * (2 * m + 1) = b * f * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H4)) (hn1)
  have hn3 : a ^ 2 * (2 * m + 1) ≠ 0 := by
    rw [show a ^ 2 * (2 * m + 1) = (2 * m + 1) * a ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H2)
  refine ⟨⟨⟨⟨H14, hp3.1⟩, H14, H13⟩, H14⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H10)), H14, H11⟩,
      H14, H13⟩, hn2⟩, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H10)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * (-(A * b) + B * a) * (a * n + a + b * I.fn .csc
      (e + f * x) * m + b * I.fn .csc (e + f * x) * n + b * I.fn .csc (e + f * x)))) / (b *
      (2 * m + 1) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H10)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * (-(A * a * b * I.fn .csc (e + f * x) ^ 2 * n) - A * a * b * I.fn .csc
      (e + f * x) ^ 2 - A * b ^ 2 * I.fn .csc (e + f * x) ^ 3 * m - A * b ^ 2 * I.fn .csc
      (e + f * x) ^ 3 * n - A * b ^ 2 * I.fn .csc (e + f * x) ^ 3 + B * a ^ 2 * I.fn .csc
      (e + f * x) ^ 2 * n + B * a ^ 2 * I.fn .csc (e + f * x) ^ 2 - B * a ^ 2 * n + B * a * b *
      I.fn .csc (e + f * x) ^ 3 * m + B * a * b * I.fn .csc (e + f * x) ^ 3 * n + B * a * b * I.fn
      .csc (e + f * x) ^ 3 - 2 * B * a * b * I.fn .csc (e + f * x) * n - B * b ^ 2 * I.fn .csc
      (e + f * x) ^ 2 * n))) / (b * (2 * m + 1) * a ^ 2 * (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H10)
  have hx2 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
