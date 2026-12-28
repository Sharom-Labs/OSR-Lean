module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #5: retain the isotropic identity and the conditions required by the written formula. -/
def rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction with
  id := "integration.rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:5"
  conditions := [.ne (.var "a") (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders.conditions rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders.body
        rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders.result rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d at *
  obtain ⟨hv1, hq1, hn1, H2⟩ := hc
  have hv2 : b ≠ 0 := fun h => hv1 ((pow_eq_zero_iff two_ne_zero).1 (by
    simpa [h] using hq1))
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]

  have hn2 : 2 * a * f * m ≠ 0 := by
    rw [show 2 * a * f * m = 2 * a * f * m by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H2)) (hn1)
  refine ⟨⟨H5, hp2.1⟩, ⟨⟨⟨⟨H5, H4⟩, hn2⟩, mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (hv2)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H5 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * (a * d - b * c)) / (2 * a * b *
      (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then 1 else if s = "n" then 0
      else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq,
    Complex.one_mem_slitPlane, K.pow_neg_one]

/-- #6: retain the isotropic identity and the conditions required by the written formula. -/
def rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction with
  id := "integration.rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:6"
  conditions := [.ne (.var "b") (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0)] }

theorem rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders.conditions rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders.body
        rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders.result rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d at *
  obtain ⟨hv1, hq1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨H6, H5⟩, ⟨⟨⟨⟨H6, H5⟩, mul_ne_zero (H2) (H3)⟩, hv1⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * d) / (b * (a + b * I.tan
      (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then -1 else if s = "n" then 0
      else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq,
    Complex.one_mem_slitPlane, K.pow_neg_one]

/-- #21: retain the isotropic identity and the conditions required by the written formula. -/
def rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction with
  id := "integration.rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m:21"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders.conditions rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders.body
        rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders.result rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d at *
  obtain ⟨hv1, hn1, hq1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]

  have hn2 : 2 * a ^ 3 * f * m ≠ 0 := by
    rw [show 2 * a ^ 3 * f * m = 2 * f * m * a ^ 3 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)) (pow_ne_zero _ hv1)
  refine ⟨⟨⟨H5, hp2.1⟩, H5⟩, ⟨⟨⟨⟨H5, H4⟩, hn2⟩, mul_ne_zero (by norm_num) (pow_ne_zero _ (hv1))⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H5 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m *
      (a ^ 2 * c ^ 2 + 4 * a ^ 2 * c * d * I.tan (e + f * x) + 2 * a ^ 2 * d ^ 2 * I.tan
      (e + f * x) ^ 2 - a ^ 2 * d ^ 2 + 4 * a * b * c * d * I.tan
      (e + f * x) ^ 2 + 2 * a * b * c * d + 2 * a * b * d ^ 2 * I.tan
      (e + f * x) ^ 3 + b ^ 2 * d ^ 2 * I.tan (e + f * x) ^ 2 + b ^ 2 * d ^ 2))) / (2 * a ^ 3 *
      (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then 1 else if s = "n" then 0
      else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionForComplexOrders, rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq,
    Complex.one_mem_slitPlane, K.pow_neg_one]

end OSR.Rubi
