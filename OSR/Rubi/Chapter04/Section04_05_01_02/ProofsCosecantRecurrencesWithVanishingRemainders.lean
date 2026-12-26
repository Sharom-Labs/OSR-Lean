module

public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules017To030WithPowersOfLinearInCscAndCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules031To050WithPowersOfCscAndLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules029To031OfPowerOfLinearInCscAndCscPowerByReduction
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules037To038OfCscPowerByReduction
public import OSR.Toolkit.CosecantReduction
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Cosecant recurrences without exponent selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written recurrence without exponent selection tests. -/
def rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction with
  id := "integration.rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions"
  conditions := [.or (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.eq (.var "m") (.int 0)),
    .or (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.eq (.var "n") (.int 1)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

section
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.conditions rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.body rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.result rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions, rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    mul_neg, one_mul, neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n at *
  obtain ⟨hm, hn, H1, H2, H3, hn1⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : a * f * (2 * m + 1) ≠ 0 := by
    rw [show a * f * (2 * m + 1) = a * f * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H3)) (hn1)
  have hn3 : a * b * (2 * m + 1) ≠ 0 := by
    rw [show a * b * (2 * m + 1) = a * b * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H2)) (hn1)
  refine ⟨⟨⟨⟨H8, hp4.1⟩, H8, hp1.1⟩, H8⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H8, H7⟩, H8,
      hp1.1⟩, hn2⟩, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * b * (a * n + b * I.fn .csc (e + f * x) * m + b * I.fn .csc
      (e + f * x) * n))) / (a * I.fn .csc (e + f * x) * (2 * m + 1) * (a + b * I.fn .csc
      (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hq1 : a ^ 2 + -b ^ 2 = 0 ∨ m = 0 ∧ n = 1 := by
    simp only [neg_mul, one_mul] at hm hn
    tauto
  have hd : d ≠ 0 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H9)).1
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  rcases hq1 with hq1 | ⟨hm, hn⟩
  · linear_combination -(X2 * X3 * (a * n - a + b * X1 * m + b * X1 * n - b * X1)) * hq1
  · subst m n
    ring

theorem rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.HoldsForAllExponents .complex := rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

end

/-- The written recurrence without exponent selection tests. -/
def rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction with
  id := "integration.rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .mul (.var "m") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (-1))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)] }

section
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.conditions rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.body rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.result rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions, rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    mul_neg, one_mul, neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, hn, H3, H4⟩ := hc
  have H1 : m + n + -1 * 1 ≠ 0 := by simpa only [mul_one] using hn
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10)
      (by linear_combination d * h)
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 2)
      (r := P.pow (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹)
      1 (-2) H10 rfl (by push_cast; ring)
      (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 2 + -1)
      (r := P.pow (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 3)⁻¹)
      1 (-3) H10 rfl (by push_cast; ring)
      (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H9, H8⟩, H9, hp2.1⟩, H9⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H9, H8⟩, H9,
      hp2.1⟩, mul_ne_zero (H4) (H1)⟩, mul_ne_zero (H3) (H1)⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn
      (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc (e + f * x)) n * (a * n - a + b * I.fn .csc (e + f * x) * m + b * I.fn .csc
      (e + f * x) * n - b * I.fn .csc (e + f * x))) / (I.fn .csc (e + f * x) ^ 2 * (m +
      n - 1) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H7)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc (e + f * x)) n) / (b * I.fn .csc (e + f * x) * (m + n - 1) *
      (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  rw [show m + n - 1 = m + n + -1 * 1 by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize I.fn .cot (e + f * x) = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + -1 * 1 = D2 at *
  have hd := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H10)).1
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.HoldsForAllExponents .complex := rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
