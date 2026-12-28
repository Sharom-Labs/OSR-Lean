module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #34: retain the isotropic identity and the conditions required by the written formula. -/
def rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction with
  id := "integration.rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:34"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders.conditions rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders.body
        rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders.result rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hv2, hq1, hn1, H3, H4⟩ := hc
  have hbcd : a * d + b * c ≠ 0 := fun h => hv2 (by linear_combination h)
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 2) (r := P.pow (a + b * I.tan
      (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 2 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 3)⁻¹) 1 (-3) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_zero, pow_one,
            mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]

  have hn2 : d * f * (b * c + a * d) * (n + 1) ≠ 0 := by
    rw [show d * f * (b * c + a * d) * (n + 1) = (n + 1) * d * f * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H3)) (H4)) (hbcd)
  have hn3 : d * (b * c + a * d) * (n + 1) ≠ 0 := by
    rw [show d * (b * c + a * d) * (n + 1) = (n + 1) * d * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H3)) (hbcd)
  refine ⟨⟨⟨⟨H7, hp1.1⟩, H7, hp2.1⟩, H7⟩, ⟨⟨⟨⟨⟨H7, hp1.1⟩, H7, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * I.tan (e + f * x) * (a ^ 2 * c * d * m + a ^ 2 * c * d * n - a ^ 2 * c * d +
      a ^ 2 * d ^ 2 * m * I.tan (e + f * x) - 2 * a ^ 2 * d ^ 2 * I.tan
      (e + f * x) - a * b * c ^ 2 * m + 2 * a * b * c ^ 2 - a * b * c * d * m * I.tan
      (e + f * x) + 2 * a * b * c * d * n * I.tan (e + f * x) + 4 * a * b * c * d * I.tan
      (e + f * x) + b ^ 2 * c * d * n * I.tan (e + f * x) ^ 2 + b ^ 2 * c * d * I.tan
      (e + f * x) ^ 2))) / (d * (n + 1) * (a + b * I.tan (e + f * x)) ^ 3 * (a * d + b * c))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn4 : b * c + a * d ≠ 0 := fun h => hbcd (by linear_combination h)
  have hn5 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show a * d + b * c = b * c + a * d by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : b * c + a * d = D2 at *
  generalize eD3 : n + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then 0 else if s = "n" then 1
      else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq,
    Complex.one_mem_slitPlane, K.pow_neg_one]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

/-- #37: retain the isotropic identity and the conditions required by the written formula. -/
def rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction with
  id := "integration.rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:37"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int (1)))) (.int (0)),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders.conditions rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders.body
        rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders.result rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 2) (r := P.pow
      (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1
      (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 2 + -1) (r :=
      P.pow (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 3)⁻¹) 1
      (-3) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_zero, pow_one,
            mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨H8, hp1.1⟩, H8, H9⟩, H8⟩, ⟨⟨⟨⟨⟨H8, hp1.1⟩, H8, hp2.1⟩, mul_ne_zero (mul_ne_zero (H4)
      (H5)) (H3)⟩, mul_ne_zero (H4) (H3)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H8 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * (a * c * I.tan (e + f * x) * (2 * m) - 4 * a * c * I.tan
      (e + f * x) + 2 * a * d * n + 2 * a * d + b * c * I.tan (e + f * x) ^ 2 *
      (2 * m) - 4 * b * c * I.tan (e + f * x) ^ 2 + b * c * (2 * m) - 4 * b * c + 2 * b * d * n *
      I.tan (e + f * x) + b * d * I.tan (e + f * x) * (2 * m) - 2 * b * d * I.tan (e + f * x))) /
      (d * (2 * n + (2 * m) - 2) * (a + b * I.tan (e + f * x)) ^ 3)) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  rw [show 2 * n + (2 * m) - 2 = 2 * (m + n + -1 * 1) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then 1 / 3 else if s = "n" then 0
      else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq,
    Complex.one_mem_slitPlane, K.pow_neg_one]

/-- #39: retain the isotropic identity and the conditions required by the written formula. -/
def rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction with
  id := "integration.rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:39"
  conditions := [.ne (.var "a") (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders.conditions rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders.body
        rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders.result rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hv1, hq1, hn1, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.tan (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.tan
      (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]

  have hn2 : 2 * a * f * m ≠ 0 := by
    rw [show 2 * a * f * m = 2 * a * f * m by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H3)) (hn1)
  have hn3 : 2 * a ^ 2 * m ≠ 0 := by
    rw [show 2 * a ^ 2 * m = 2 * m * a ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ hv1)
  refine ⟨⟨⟨⟨H6, hp4.1⟩, H6, hp5.1⟩, H6⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * (a * c * m + 2 * a * d * m * I.tan (e + f * x) - a * d * n * I.tan
      (e + f * x) + a * d * I.tan (e + f * x) + b * d * m * I.tan
      (e + f * x) ^ 2 - b * d * n * I.tan (e + f * x) ^ 2 + b * d * I.tan (e + f * x) ^ 2))) /
      (2 * m * a ^ 2 * (a + b * I.tan (e + f * x)) * (c + d * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then 1 else if s = "n" then 0
      else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq,
    Complex.one_mem_slitPlane, K.pow_neg_one]

end OSR.Rubi
