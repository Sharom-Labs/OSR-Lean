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

/-- #26: retain the isotropic identity and the conditions required by the written formula. -/
def rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction with
  id := "integration.rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:26"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)),
    .eq (.app2 .add (.var "m") (.var "n")) (.int (0)),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.var "f")
      (.int 0)] }

theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders.conditions rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders.body
        rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders.result rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hv2, hq1, hq2, H3, H4⟩ := hc
  obtain rfl : m = -n := by linear_combination hq2
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n) + -1 * 1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n) + -1 * 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n) * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_zero, pow_one,
            mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : f * ((-n) + -1 * 1) * (a * c + -1 * b * d) ≠ 0 := by
    rw [show f * ((-n) + -1 * 1) * (a * c + -1 * b * d) = (-1) * (n + 1) * f *
        (a * c - b * d) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (by simpa [sub_eq_add_neg, neg_mul] using hv2)
  have hn2 : a * c + -1 * b * d ≠ 0 := fun h => hv2 (by linear_combination h)
  refine ⟨⟨⟨H7, hp1.1⟩, H7, hp2.1⟩, ⟨⟨⟨⟨⟨H7, hp1.1⟩, H7, hp2.1⟩, hn1⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) (-n) * P.pow (c + d * I.tan
      (e + f * x)) n * (a * c + 2 * a * d * I.tan (e + f * x) + b * d * I.tan (e + f * x) ^ 2)) /
      ((a + b * I.tan (e + f * x)) ^ 2 * (a * c - b * d))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : (-n) + -1 * 1 ≠ 0 := fun h => H3 (by linear_combination -h)
  rw [show a * c - b * d = a * c + -1 * b * d by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) (-n) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (-n) + -1 * 1 = D2 at *
  generalize eD3 : a * c + -1 * b * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then -2 else if s = "n" then 2
      else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq,
    Complex.one_mem_slitPlane, K.pow_neg_one]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

/-- #27: retain the isotropic identity and the conditions required by the written formula. -/
def rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction with
  id := "integration.rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:27"
  conditions := [.ne (.var "b") (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)),
    .eq (.app2 .add (.var "m") (.var "n")) (.int (0)),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders.conditions rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders.body
        rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders.result rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hv1, hq1, hq2, hn1, H3⟩ := hc
  obtain rfl : m = -n := by linear_combination hq2
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n) + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) (-n) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n) + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) (-n) * (a + b * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]

  have hn2 : 2 * b * f * (-n) ≠ 0 := by
    rw [show 2 * b * f * (-n) = (-2) * b * f * n by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H3)) (hn1)
  refine ⟨⟨⟨H6, hp3.1⟩, H6, hp4.1⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, H7⟩, hn2⟩, mul_ne_zero (by norm_num)
      (pow_ne_zero _ (hv1))⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) (-n) * P.pow (c + d * I.tan
      (e + f * x)) n * (a * c + 2 * b * c * I.tan (e + f * x) + b * d * I.tan (e + f * x) ^ 2))) /
      (2 * b ^ 2 * (a + b * I.tan (e + f * x)) * (c + d * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) (-n) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then 2 else if s = "n" then -2
      else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq,
    Complex.one_mem_slitPlane, K.pow_neg_one]

/-- #28: retain the isotropic identity and the conditions required by the written formula. -/
def rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction with
  id := "integration.rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:28"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)),
    .eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1))) (.int (0)),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders.conditions rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders.body
        rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders.result rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, hq2, hn1, H3⟩ := hc
  obtain rfl : m = -n - 1 := by linear_combination hq2
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n - 1) + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n - 1) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_zero, pow_one,
            mul_one])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n - 1) + 1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n - 1) * (a + b * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]

  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : 2 * f * (-n - 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * f * (-n - 1) * (b * c + -1 * a * d) = 2 * (n + 1) * f * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨⟨H6, hp4.1⟩, H6, H7⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, hn3⟩, mul_ne_zero (by norm_num) (hv1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) (-n - 1) * P.pow (c + d * I.tan
      (e + f * x)) n * I.tan (e + f * x) ^ 2) / (2 * a * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : -n - 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize P.pow (a + b * X1) (-n - 1) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -n - 1 = D2 at *
  generalize eD3 : b * c + -1 * a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then 1 else if s = "n" then -2
      else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq,
    Complex.one_mem_slitPlane, K.pow_neg_one]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

/-- #29: retain the isotropic identity and the conditions required by the written formula. -/
def rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction with
  id := "integration.rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:29"
  conditions := [.ne (.var "b") (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)),
    .ne (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2)))) (.int (0)),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1))) (.int (0)),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.var "f")
      (.int 0)] }

theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders.conditions rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders.body
        rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders.result rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hv1, hq1, H2, hq2, H3, H4⟩ := hc
  obtain rfl : m = -n - 1 := by linear_combination hq2
  have hv2 : a * c - b * d ≠ 0 := fun h => (mul_ne_zero H2 (pow_ne_zero 2 hv1))
      (by linear_combination (-1) * ((a * c + b * d) * h + (-c ^ 2) * hq1))
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n - 1) + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n - 1) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_zero, pow_one,
            mul_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : f * (-n - 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show f * (-n - 1) * (c ^ 2 + d ^ 2) = (-1) * (n + 1) * f * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H2)
  have hn2 : a * c + -1 * b * d ≠ 0 := fun h => hv2 (by linear_combination h)
  refine ⟨⟨⟨H7, H6⟩, H7, hp1.1⟩, ⟨⟨⟨⟨⟨H7, H6⟩, H7, hp1.1⟩, hn1⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) (-n - 1) * P.pow (c + d * I.tan
      (e + f * x)) n * d * (c + d * I.tan (e + f * x)) * (c * I.tan (e + f * x) + d)) /
      ((a + b * I.tan (e + f * x)) * (a * c - b * d) * (c ^ 2 + d ^ 2))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : -n - 1 ≠ 0 := fun h => H3 (by linear_combination -h)
  rw [show a * c - b * d = a * c + -1 * b * d by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize P.pow (a + b * X1) (-n - 1) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -n - 1 = D2 at *
  generalize eD3 : c ^ 2 + d ^ 2 = D3 at *
  generalize eD4 : a * c + -1 * b * d = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then -2 else if s = "n" then 1
      else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq,
    Complex.one_mem_slitPlane, K.pow_neg_one]

end OSR.Rubi
