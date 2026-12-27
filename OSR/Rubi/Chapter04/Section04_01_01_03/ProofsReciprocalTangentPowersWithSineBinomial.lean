module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written formula without the order tests used to select it. -/
def rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction with
  id := "integration.rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors.conditions rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors.body rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors.result rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors, rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨H2, H3, H4, hOrder⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H7 (by linear_combination I.tan (e + f * x) ^ 3 * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn3 : I.sin (e + f * x) ^ 3 ≠ 0 := by
    rw [show I.sin (e + f * x) ^ 3 = I.sin (e + f * x) ^ 3 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : 2 * m + 2 ≠ 0 := fun h => hOrder (by linear_combination (1 / 2) * h)
  have hn5 : 3 * a ^ 2 * b * f * (m + 1) * I.sin (e + f * x) ^ 2 ≠ 0 := by
    rw [show 3 * a ^ 2 * b * f * (m + 1) * I.sin (e + f * x) ^ 2 = (3 / 2) * b * f *
        ((2 * m) + 2) * a ^ 2 * I.sin (e + f * x) ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4))
        (hn4)) (pow_ne_zero _ H2)) (pow_ne_zero _ hn2)
  have hn6 : 3 * a ^ 2 * b * (m + 1) ≠ 0 := by
    rw [show 3 * a ^ 2 * b * (m + 1) = (3 / 2) * b * ((2 * m) + 2) * a ^ 2 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn4)) (pow_ne_zero _ H2)
  refine ⟨⟨hp1.1, hn3⟩, ⟨⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4))
      (hn3)⟩, hp1.1, hn5⟩, hn6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * (I.cos
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x)) * (I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2 + I.sin (e + f * x) ^ 2) * (24 * a ^ 3 * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) + 24 * a ^ 3 * I.sin (e + f * x) ^ 3 - 24 * a ^ 3 * I.sin
      (e + f * x) - 6 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) + 12 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) ^ 2 + 6 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * (2 * m) + 12 * a ^ 2 * b * I.cos
      (e + f * x) ^ 2 + 24 * a ^ 2 * b * I.sin (e + f * x) ^ 4 - 24 * a ^ 2 * b * I.sin
      (e + f * x) ^ 2 - a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) *
      (2 * m) ^ 2 + 6 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) *
      (2 * m) - 8 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) - a * b ^ 2 * I.sin
      (e + f * x) ^ 3 * (2 * m) ^ 2 + 6 * a * b ^ 2 * I.sin (e + f * x) ^ 3 *
      (2 * m) - 8 * a * b ^ 2 * I.sin (e + f * x) ^ 3 + a * b ^ 2 * I.sin (e + f * x) *
      (2 * m) ^ 2 - 6 * a * b ^ 2 * I.sin (e + f * x) * (2 * m) + 8 * a * b ^ 2 * I.sin
      (e + f * x) - b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) ^ 2 + 6 * b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) - 8 * b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 - b ^ 3 * I.sin
      (e + f * x) ^ 4 * (2 * m) ^ 2 + 6 * b ^ 3 * I.sin (e + f * x) ^ 4 *
      (2 * m) - 8 * b ^ 3 * I.sin (e + f * x) ^ 4 + b ^ 3 * I.sin (e + f * x) ^ 2 *
      (2 * m) ^ 2 - 6 * b ^ 3 * I.sin (e + f * x) ^ 2 * (2 * m) + 8 * b ^ 3 * I.sin
      (e + f * x) ^ 2)) / (6 * b * ((2 * m) + 2) * a ^ 2 * I.cos (e + f * x) ^ 3 * I.sin
      (e + f * x) ^ 4 * I.tan (e + f * x) ^ 4)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * (24 * a ^ 3 * I.sin
      (e + f * x) - 6 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * (2 * m) - 12 * a ^ 2 * b * I.cos
      (e + f * x) ^ 2 + 24 * a ^ 2 * b * I.sin (e + f * x) ^ 2 - a * b ^ 2 * I.sin (e + f * x) *
      (2 * m) ^ 2 + 6 * a * b ^ 2 * I.sin (e + f * x) * (2 * m) - 8 * a * b ^ 2 * I.sin
      (e + f * x) - b ^ 3 * I.sin (e + f * x) ^ 2 * (2 * m) ^ 2 + 6 * b ^ 3 * I.sin
      (e + f * x) ^ 2 * (2 * m) - 8 * b ^ 3 * I.sin (e + f * x) ^ 2)) / (6 * b *
      ((2 * m) + 2) * a ^ 2 * I.cos (e + f * x) ^ 4 * I.tan (e + f * x) ^ 4)) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H6)
  have hn7 : m + 1 ≠ 0 := by
    rw [show m + 1 = (1 / 2) * ((2 * m) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn4)
  rw [show (2 * m) + 2 = 2 * (m + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- The written formula without the order tests used to select it. -/
def rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction with
  id := "integration.rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors.conditions rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors.body rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors.result rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors, rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨H2, H4⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m) 1 0 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H8 (by linear_combination I.tan (e + f * x) ^ 3 * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn3 : I.sin (e + f * x) ^ 2 ≠ 0 := by
    rw [show I.sin (e + f * x) ^ 2 = I.sin (e + f * x) ^ 2 by ring]
    exact pow_ne_zero _ hn2
  refine ⟨⟨H6, hn3⟩, ⟨⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4))
      (pow_ne_zero _ (hn2))⟩, hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (H2))) (H4)) (hn3)⟩, mul_ne_zero (by norm_num) (pow_ne_zero _ (H2))⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * (I.cos
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x)) * (I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2 + I.sin (e + f * x) ^ 2) * (24 * a ^ 2 * I.cos
      (e + f * x) ^ 2 + 24 * a ^ 2 * I.sin (e + f * x) ^ 4 - 24 * a ^ 2 * I.sin
      (e + f * x) ^ 2 - b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) ^ 2 + 6 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) - 8 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 - b ^ 2 * I.sin
      (e + f * x) ^ 4 * (2 * m) ^ 2 + 6 * b ^ 2 * I.sin (e + f * x) ^ 4 *
      (2 * m) - 8 * b ^ 2 * I.sin (e + f * x) ^ 4 + b ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) ^ 2 - 6 * b ^ 2 * I.sin (e + f * x) ^ 2 * (2 * m) + 8 * b ^ 2 * I.sin
      (e + f * x) ^ 2)) / (24 * a ^ 2 * I.cos (e + f * x) ^ 3 * I.sin (e + f * x) ^ 4 * I.tan
      (e + f * x) ^ 4)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (24 * a ^ 2 * I.cos
      (e + f * x) ^ 2 - 24 * a ^ 2 * I.sin (e + f * x) ^ 2 + b ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) ^ 2 - 6 * b ^ 2 * I.sin (e + f * x) ^ 2 * (2 * m) + 8 * b ^ 2 * I.sin
      (e + f * x) ^ 2))) / (24 * a ^ 2 * I.cos (e + f * x) ^ 4 * I.tan (e + f * x) ^ 4))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H7)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  field_simp
  ring

theorem rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- The written formula without the order tests used to select it. -/
def rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction with
  id := "integration.rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0)] }

private theorem rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionWithWrittenDivisors.conditions rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionWithWrittenDivisors.body rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionWithWrittenDivisors.result rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionWithWrittenDivisors, rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hn4, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H9 (by linear_combination I.tan (e + f * x) ^ 5 * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn3 : I.sin (e + f * x) ^ 4 ≠ 0 := by
    rw [show I.sin (e + f * x) ^ 4 = I.sin (e + f * x) ^ 4 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : 2 * m - 2 ≠ 0 := fun h => hn4 (by linear_combination (1 / 2) * h)
  have hn5 : (2 * m) ≠ 0 := fun h => H6 (by
    rw [show m = (2 * m) * (1 / 2) by (field_simp <;> ring), h, zero_mul])
  have hn6 : b ^ 2 * f * m * (m + -1 * 1) * I.sin (e + f * x) ^ 3 ≠ 0 := by
    rw [show b ^ 2 * f * m * (m + -1 * 1) * I.sin (e + f * x) ^ 3 =
        (1 / 4) * ((2 * m) - 2) * f * (2 * m) * b ^ 2 * I.sin (e + f * x) ^ 3 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn4))
        (H5)) (hn5)) (pow_ne_zero _ H4)) (pow_ne_zero _ hn2)
  have hn7 : 20 * a ^ 2 * b ^ 2 * m * (m + -1 * 1) ≠ 0 := by
    rw [show 20 * a ^ 2 * b ^ 2 * m * (m + -1 * 1) = 5 * ((2 * m) - 2) *
        (2 * m) * a ^ 2 * b ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5))
        (pow_ne_zero _ H3)) (pow_ne_zero _ H4)
  refine ⟨⟨H7, hn3⟩, ⟨⟨⟨⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H5))
      (pow_ne_zero _ (hn2))⟩, hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (H3))) (H5)) (hn3)⟩, hp1.1, hn6⟩, hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero
      (H4) (H5)) (H6)) (pow_ne_zero _ (hn2))⟩, hn7⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (I.cos
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x)) * (I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2 - I.cos (e + f * x) * I.sin (e + f * x) * I.tan (e + f * x) + I.sin
      (e + f * x) ^ 2) * (I.cos (e + f * x) ^ 2 * I.tan (e + f * x) ^ 2 + I.cos (e + f * x) * I.sin
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x) ^ 2) * (960 * a ^ 4 * I.cos
      (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 + 960 * a ^ 4 * I.sin
      (e + f * x) ^ 4 - 960 * a ^ 4 * I.sin (e + f * x) ^ 2 + 160 * a ^ 3 * b * I.cos
      (e + f * x) ^ 2 * I.sin (e + f * x) ^ 3 * (2 * m) + 160 * a ^ 3 * b * I.sin
      (e + f * x) ^ 5 * (2 * m) - 160 * a ^ 3 * b * I.sin (e + f * x) ^ 3 *
      (2 * m) - 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 4 *
      (2 * m) ^ 2 + 320 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 4 *
      (2 * m) - 320 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) ^ 4 - 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (2 * m) ^ 2 + 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (2 * m) + 160 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 6 *
      (2 * m) - 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 6 - 160 * a ^ 2 * b ^ 2 * I.sin
      (e + f * x) ^ 4 * (2 * m) ^ 2 + 160 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 *
      (2 * m) + 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 + 160 * a ^ 2 * b ^ 2 * I.sin
      (e + f * x) ^ 2 * (2 * m) ^ 2 - 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) + b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) ^ 4 - 16 * b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) ^ 3 + 76 * b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) ^ 2 - 96 * b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) + b ^ 4 * I.sin (e + f * x) ^ 4 * (2 * m) ^ 4 - 16 * b ^ 4 * I.sin
      (e + f * x) ^ 4 * (2 * m) ^ 3 + 76 * b ^ 4 * I.sin (e + f * x) ^ 4 *
      (2 * m) ^ 2 - 96 * b ^ 4 * I.sin (e + f * x) ^ 4 * (2 * m) - b ^ 4 * I.sin
      (e + f * x) ^ 2 * (2 * m) ^ 4 + 16 * b ^ 4 * I.sin (e + f * x) ^ 2 *
      (2 * m) ^ 3 - 76 * b ^ 4 * I.sin (e + f * x) ^ 2 * (2 * m) ^ 2 + 96 * b ^ 4 * I.sin
      (e + f * x) ^ 2 * (2 * m)))) / (80 * ((2 * m) - 2) * (2 * m) * a ^ 2 * b ^ 2 * I.cos
      (e + f * x) ^ 5 * I.sin (e + f * x) ^ 6 * I.tan (e + f * x) ^ 6)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (960 * a ^ 4 * I.sin
      (e + f * x) ^ 2 + 160 * a ^ 3 * b * I.sin (e + f * x) ^ 3 *
      (2 * m) + 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 4 *
      (2 * m) ^ 2 - 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 4 *
      (2 * m) - 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) ^ 2 + 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) + 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (2 * m) ^ 2 - 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (2 * m) + 160 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 *
      (2 * m) - 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 - 160 * a ^ 2 * b ^ 2 * I.sin
      (e + f * x) ^ 2 * (2 * m) ^ 2 + 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 2 *
      (2 * m) + b ^ 4 * I.sin (e + f * x) ^ 2 * (2 * m) ^ 4 - 16 * b ^ 4 * I.sin
      (e + f * x) ^ 2 * (2 * m) ^ 3 + 76 * b ^ 4 * I.sin (e + f * x) ^ 2 *
      (2 * m) ^ 2 - 96 * b ^ 4 * I.sin (e + f * x) ^ 2 * (2 * m)))) / (80 * ((2 * m) - 2) *
      (2 * m) * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 6 * I.tan (e + f * x) ^ 6)) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H8)
  have hn8 : m + -1 * 1 ≠ 0 := by
    rw [show m + -1 * 1 = (1 / 2) * ((2 * m) - 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn4)
  rw [show (2 * m) - 2 = 2 * (m + -1 * 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : m + -1 * 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
