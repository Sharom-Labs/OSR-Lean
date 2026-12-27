module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Recurrences for affine sine powers without order selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written recurrence with only its formula conditions. -/
def rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction with
  id := "integration.rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m")))) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.var "n")))) (.int 0)] }

theorem rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionWithDenominatorConditions.conditions rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionWithDenominatorConditions.body rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H3, H4, H5, hn1, hq0, hqS⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : a * f * (2 * m + 1) ≠ 0 := by
    rw [show a * f * (2 * m + 1) = a * f * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H5)) (hn1)
  have hn3 : a * b * (2 * m + 1) ≠ 0 := by
    rw [show a * b * (2 * m + 1) = a * b * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H4)) (hn1)
  refine ⟨⟨hp3.1, hp4.1⟩, ⟨⟨⟨H8, H9⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * b * (a * d * n + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x))) / (a * (2 * m + 1) * (a + b * I.sin
      (e + f * x)) * (c + d * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hweighted : (a ^ 2 + -b ^ 2) * ((a * d * n + b * c * m) + (b * d * (m + n)) * I.sin (e + f * x)) = 0 := by
    linear_combination hq0 + I.sin (e + f * x) * hqS
  refine eq_of_eq_add_mul_sub (-P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin (e + f * x)) n / (a * b * (2 * m + 1) * (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)))) hweighted ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : 2 * m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

/-- The written recurrence with only its formula conditions. -/
def rubi04_01_02_01Rule032TwoPowersOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction with
  id := "integration.rubi04_01_02_01Rule032TwoPowersOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m"))))) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "n"))))) (.int 0)] }

theorem rubi04_01_02_01Rule032TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule032TwoPowersOfLinearInSinReductionWithDenominatorConditions.conditions rubi04_01_02_01Rule032TwoPowersOfLinearInSinReductionWithDenominatorConditions.body rubi04_01_02_01Rule032TwoPowersOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule032TwoPowersOfLinearInSinReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule032TwoPowersOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H3, H4, H5, hn1, hq0, hqS⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.sin (e + f * x)) n * ((c + d * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.sin
      (e + f * x)) n * ((c + d * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : a * f * (2 * m + 1) ≠ 0 := by
    rw [show a * f * (2 * m + 1) = a * f * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H5)) (hn1)
  have hn3 : a * b * (2 * m + 1) ≠ 0 := by
    rw [show a * b * (2 * m + 1) = a * b * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H4)) (hn1)
  refine ⟨⟨hp4.1, hp5.1⟩, ⟨⟨⟨H7, hp1.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * (a * d - b * c) * (a * d * n - a * d + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x) - b * d * I.sin (e + f * x)))) / (a *
      (2 * m + 1) * (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) ^ 2)) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  have hweighted : (a ^ 2 + -b ^ 2) * ((a * d * (m - n + 1) - b * c * m) + (b * d * (1 - n)) * I.sin (e + f * x)) = 0 := by
    linear_combination hq0 + I.sin (e + f * x) * hqS
  refine eq_of_eq_add_mul_sub (P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin (e + f * x)) n / (a * b * (2 * m + 1) * (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)))) hweighted ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : 2 * m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_02_01Rule032TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule032TwoPowersOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_01_02_01Rule032TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule032TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule032TwoPowersOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule032TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

/-- The written recurrence with only its formula conditions. -/
def rubi04_01_02_01Rule033TwoPowersOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction with
  id := "integration.rubi04_01_02_01Rule033TwoPowersOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m")))) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.int 0)] }

theorem rubi04_01_02_01Rule033TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule033TwoPowersOfLinearInSinReductionWithDenominatorConditions.conditions rubi04_01_02_01Rule033TwoPowersOfLinearInSinReductionWithDenominatorConditions.body rubi04_01_02_01Rule033TwoPowersOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule033TwoPowersOfLinearInSinReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule033TwoPowersOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H3, H5, hn1, H1, hq0, hqS⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : a * f * (2 * m + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show a * f * (2 * m + 1) * (b * c + -1 * a * d) = (-1) * (2 * m + 1) * a * f *
        (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (H5)) (hn2)
  have hn4 : a * (2 * m + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show a * (2 * m + 1) * (b * c + -1 * a * d) = (-1) * (2 * m + 1) * a *
        (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨hp4.1, H9⟩, ⟨⟨⟨H8, hp1.1⟩, hn3⟩, hn4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * b ^ 2 * (a * d * n + a * d + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x)))) / (a *
      (2 * m + 1) * (a + b * I.sin (e + f * x)) * (a * d - b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hweighted : (a ^ 2 + -b ^ 2) * ((a * d * (n + 1) + b * c * m) + (b * d * (m + n + 1)) * I.sin (e + f * x)) = 0 := by
    linear_combination hq0 + I.sin (e + f * x) * hqS
  refine eq_of_eq_add_mul_sub (P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin (e + f * x)) n / (a * (2 * m + 1) * (a + b * I.sin (e + f * x)) * (a * d - b * c))) hweighted ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  generalize eD3 : b * c + -1 * a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_02_01Rule033TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule033TwoPowersOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_01_02_01Rule033TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule033TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule033TwoPowersOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule033TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
