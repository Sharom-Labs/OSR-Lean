module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.ProofsRules009To010OfPowerOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_01_03.ProofsRules011To013OfPowerOfLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written formula without the order tests used to select it. -/
def rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction with
  id := "integration.rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)] }

private theorem rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors.body rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨hq1, H1, hOrder⟩ := hc
  have hn1 : 2 * m - 1 ≠ 0 := fun h => hOrder (by linear_combination h)
  obtain ⟨H4, H5⟩ := hF
  have H2 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by linear_combination a * h - hq1)]; ring)
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : a * f * (2 * m + -1 * 1) * I.cos (e + f * x) ≠ 0 := by
    rw [show a * f * (2 * m + -1 * 1) * I.cos (e + f * x) = a * I.cos (e + f * x) * f *
        (2 * m - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) ((L.fn.tan_ne _ H4))) (H1)) (hn1)
  have hn3 : a ^ 2 * (2 * m + -1 * 1) ≠ 0 := by
    rw [show a ^ 2 * (2 * m + -1 * 1) = (2 * m - 1) * a ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H2)
  refine ⟨⟨hp2.1, pow_ne_zero _ ((L.fn.tan_ne _ H4))⟩, ⟨⟨H5, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (I.cos (e + f * x) * I.tan
      (e + f * x) + I.sin (e + f * x)))) / I.cos (e + f * x)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * b ^ 2 * m) / (a *
      (2 * m - 1) * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (2 * a * m * I.sin
      (e + f * x) ^ 2 + a * m - a * I.sin (e + f * x) ^ 2 + 2 * b * m * I.sin
      (e + f * x) ^ 3 - b * I.sin (e + f * x) ^ 3))) / ((2 * m - 1) * a ^ 2 * I.cos
      (e + f * x) ^ 2 * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H4)
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : 2 * m + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show 2 * m - 1 = 2 * m + -1 * 1 by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- The written formula without the order tests used to select it. -/
def rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction with
  id := "integration.rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne (.var "m") (.int 0)] }

private theorem rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors.body rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨H1, H3, hn1⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : b * f * m * I.cos (e + f * x) ≠ 0 := by
    rw [show b * f * m * I.cos (e + f * x) = b * I.cos (e + f * x) * f * m by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) ((L.fn.tan_ne _ H4))) (H1)) (hn1)
  have hn3 : b * m ≠ 0 := by
    rw [show b * m = b * m by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H5, pow_ne_zero _ ((L.fn.tan_ne _ H4))⟩, ⟨⟨hp1.1, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (I.cos (e + f * x) * I.tan
      (e + f * x) + I.sin (e + f * x)))) / I.cos (e + f * x)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (m + 1))) / (m * I.cos
      (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H4)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  field_simp
  ring

theorem rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- The written formula without the order tests used to select it. -/
def rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate with
  id := "integration.rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors.conditions rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors.body
        rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors.result rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors, rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate, rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hq1, H1⟩ := hc
  have hw1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ hF.1) (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by linear_combination a * h - hq1)];
        ring)
  have hw2 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ hF.1) (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by linear_combination hq1 + b * h)];
        ring)
  obtain ⟨H2, H3, H4⟩ := hF
  have hp2 := L.shift (v := (a + b * I.sin (e + f * x))) (e := m + 1)
    (r := P.pow (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 (1) H2 rfl
    (by push_cast; ring) (by simp)
  have hp3 := L.shift (v := (a + b * I.sin (e + f * x))) (e := m + 1 + -1)
    (r := P.pow (a + b * I.sin (e + f * x)) m) 1 0 H2 rfl
    (by push_cast; ring) (by simp)
  simp only [hp2.2, hp3.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H4 (by linear_combination I.tan (e + f * x) * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn4 : a * f * I.tan (e + f * x) ≠ 0 := by
    rw [show a * f * I.tan (e + f * x) = a * f * I.tan (e + f * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hw1) (H1)) (hn1)
  refine ⟨⟨hp2.1, hn2⟩, ⟨⟨⟨hp2.1, H3, hn4⟩, pow_ne_zero _ (hw2)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H3 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (2 * a ^ 3 * I.cos (e + f * x) * I.sin (e + f * x) * I.tan (e + f * x) *
      (m - 1 / 2) + 3 * a ^ 3 * I.cos (e + f * x) * I.sin (e + f * x) * I.tan
      (e + f * x) + 2 * a ^ 3 * I.sin (e + f * x) ^ 2 * (m - 1 / 2) + 3 * a ^ 3 * I.sin
      (e + f * x) ^ 2 + 2 * a ^ 2 * b * I.cos (e + f * x) * I.sin (e + f * x) ^ 2 * I.tan
      (e + f * x) * (m - 1 / 2) + 3 * a ^ 2 * b * I.cos (e + f * x) * I.sin (e + f * x) ^ 2 * I.tan
      (e + f * x) - 2 * a ^ 2 * b * I.cos (e + f * x) * I.tan (e + f * x) *
      (m - 1 / 2) - a ^ 2 * b * I.cos (e + f * x) * I.tan (e + f * x) + 2 * a ^ 2 * b * I.sin
      (e + f * x) ^ 3 * (m - 1 / 2) + 3 * a ^ 2 * b * I.sin (e + f * x) ^ 3 - 2 * a ^ 2 * b * I.sin
      (e + f * x) * (m - 1 / 2) - a ^ 2 * b * I.sin (e + f * x) - 2 * a * b ^ 2 * I.cos
      (e + f * x) * I.sin (e + f * x) * I.tan (e + f * x) * (m - 1 / 2) - 3 * a * b ^ 2 * I.cos
      (e + f * x) * I.sin (e + f * x) * I.tan (e + f * x) - 2 * a * b ^ 2 * I.sin (e + f * x) ^ 2 *
      (m - 1 / 2) - 3 * a * b ^ 2 * I.sin (e + f * x) ^ 2 + 2 * b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) * (m - 1 / 2) + 3 * b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) - 2 * b ^ 3 * I.cos (e + f * x) * I.sin (e + f * x) ^ 2 * I.tan
      (e + f * x) - 2 * b ^ 3 * I.sin (e + f * x) ^ 3))) / (2 * a * I.cos (e + f * x) * I.sin
      (e + f * x) * b ^ 2 * I.tan (e + f * x) ^ 2)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * b * I.sin (e + f * x) * (2 * (m - 1 / 2) + 1))) / (2 * a * I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * I.sin (e + f * x) * (2 * a * I.sin (e + f * x) * (m - 1 / 2) + 3 * a * I.sin
      (e + f * x) + 2 * b * I.sin (e + f * x) ^ 2 * (m - 1 / 2) + 3 * b * I.sin
      (e + f * x) ^ 2 - 2 * b * (m - 1 / 2) - b))) / (2 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2)) hq1 ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H3)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X3 at *
  generalize I.tan (e + f * x) = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  field_simp
  ring

theorem rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- The written formula without the order tests used to select it. -/
def rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate with
  id := "integration.rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .mul (.var "m") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0), .ne (.var "a") (.int 0), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors.conditions rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors.body
        rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors.result rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors, rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate, rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hq1, hw1, H1⟩ := hc
  obtain ⟨H2, H3, H4⟩ := hF
  have hp2 := L.shift (v := (a + b * I.sin (e + f * x))) (e := m + -1)
    (r := P.pow (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H2 rfl
    (by push_cast; ring) (by simp)
  simp only [hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H4 (by linear_combination I.tan (e + f * x) * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn4 : f * I.tan (e + f * x) ≠ 0 := by
    rw [show f * I.tan (e + f * x) = f * I.tan (e + f * x) by ring]
    exact mul_ne_zero (H1) (hn1)
  refine ⟨⟨H2, hn2⟩, ⟨⟨⟨H2, H3, hn4⟩, hw1⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H3 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (2 * (m - 1 / 2) + 1) * (a * I.sin (e + f * x) - b))) / (2 * a * I.sin
      (e + f * x) * I.tan (e + f * x))) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * b * (2 * (m - 1 / 2) + 1))) / (2 * I.cos (e + f * x) * I.tan (e + f * x) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * I.sin (e + f * x) * (2))) / (2 * a * I.cos (e + f * x) * I.tan
      (e + f * x) * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H3)
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X3 at *
  generalize I.tan (e + f * x) = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
