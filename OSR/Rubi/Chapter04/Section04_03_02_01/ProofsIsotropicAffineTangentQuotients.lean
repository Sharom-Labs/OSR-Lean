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

/-- #30: retain the isotropic identity and the conditions required by the written formula. -/
def rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction with
  id := "integration.rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:30"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)),
    .eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.conditions rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.body
        rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.result rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, hq1, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H6, hp2.1⟩, H6⟩, ⟨⟨⟨⟨H6, H5⟩, H6, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (H1)) (H3)) (H7)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.tan (e + f * x)) n * (a * c * d * n * I.tan
      (e + f * x) ^ 2 - a * c * d - a * d ^ 2 * n * I.tan (e + f * x) - a * d ^ 2 * I.tan
      (e + f * x) - b * c ^ 2 * I.tan (e + f * x) ^ 2 + b * c * d * n * I.tan
      (e + f * x) ^ 3 - b * c * d * I.tan (e + f * x) ^ 3 - b * d ^ 2 * n * I.tan
      (e + f * x) ^ 2)) / (2 * a * (c + d * I.tan (e + f * x)) * (a + b * I.tan (e + f * x)) ^ 2 *
      (a * d - b * c))) hq1 ?_
  have hx1 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then 0 else if s = "n" then 2
      else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq,
    Complex.one_mem_slitPlane, K.pow_neg_one]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

/-- #31: retain the isotropic identity and the conditions required by the written formula. -/
def rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction with
  id := "integration.rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:31"
  conditions := [.ne (.var "a") (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.conditions rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.body
        rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.result rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨hv1, hq1, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.tan (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.tan
      (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨H6, hp3.1⟩, H6⟩, ⟨⟨⟨⟨H6, hp1.1⟩, H6, mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (hv1)) (H3)) (H7)⟩, mul_ne_zero (by norm_num) (pow_ne_zero _ (hv1))⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.tan (e + f * x)) n * (a * c + a * d * n * I.tan
      (e + f * x) + a * d * I.tan (e + f * x) + b * d * n * I.tan (e + f * x) ^ 2))) / (2 * a ^ 2 *
      (c + d * I.tan (e + f * x)) * (a + b * I.tan (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then 0 else if s = "n" then -1
      else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq,
    Complex.one_mem_slitPlane, K.pow_neg_one]

/-- #33: retain the isotropic identity and the conditions required by the written formula. -/
def rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction with
  id := "integration.rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:33"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)),
    .eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.conditions rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.body
        rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.result rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, hq1, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_zero, pow_one,
            mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H6, H5⟩, H6⟩, ⟨⟨⟨⟨H6, hp1.1⟩, H6, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (H3)) (H1)) (H7)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.tan (e + f * x)) n * I.tan (e + f * x) ^ 2 *
      (a * d * n + a * d - b * c + b * d * n * I.tan (e + f * x))) / (2 * a * (a + b * I.tan
      (e + f * x)) ^ 2 * (a * d - b * c))) hq1 ?_
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then 0 else if s = "n" then 1
      else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq,
    Complex.one_mem_slitPlane, K.pow_neg_one]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

end OSR.Rubi
