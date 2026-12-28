module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Retain the power identity and the written divisors, not the routing tests. -/
def rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction with
  id := "integration.rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:5"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.var "n")) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.conditions rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.body rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.result rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders, rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, hq2, H2, hx1⟩ := hc
  obtain rfl : m = (-1) * 2 * n := by linear_combination 2 * hq2
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have H1 : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have H4 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1
    exact (L.pow.ne_zero _ _ H9) (by simp [ha, hb])
  have H3 : (-1 : 𝕜) * 2 * n ≠ 0 := mul_ne_zero (by norm_num) hx1
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := ((-1) * 2 * n) + -1) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((-1) * 2 * n) * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .sec (e + f * x)) (e := ((-1) * 2 * n) + 2) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((-1) * 2 * n) * (d * I.fn .sec (e + f * x)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨H6, hp3.1⟩, H8, hp4.1⟩, ⟨⟨⟨⟨⟨H6, H7⟩, H8, H9⟩, mul_ne_zero (mul_ne_zero (H4) (H2))
      (H3)⟩, mul_ne_zero (by norm_num) (pow_ne_zero _ (H1))⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H6 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      ((-1) * 2 * n) * b ^ 2) / (2 * a * (a + b * I.tan (e + f * x)))) (L.fn.tan_sq_sec
      (L.fn.sec_ne _ H6)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      ((-1) * 2 * n) * (I.fn .sec (e + f * x) ^ 2 - 2)) / (2 * a * (a + b * I.tan
      (e + f * x)))) hq1 ?_
  have hx2 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  have hx3 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) n = X3 at *
  generalize P.pow (d * X1) ((-1) * 2 * n) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then -2 else if s ∈ (["a", "d", "f", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionForComplexOrders, rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two,
    Complex.I_sq, Complex.one_mem_slitPlane, ComplexFunctions.sec, K.pow_neg_one, Complex.cpow_neg_one]

/-- Retain the power identity and the written divisors, not the routing tests. -/
def rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction with
  id := "integration.rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:6"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.var "n")) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.conditions rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.body rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.result rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders, rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, hq2, H2, hn1⟩ := hc
  obtain rfl : m = (-1) * 2 * n := by linear_combination 2 * hq2
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hd : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have H4 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1
    exact (L.pow.ne_zero _ _ H9) (by simp [ha, hb])
  have H5 : b ≠ 0 := by
    intro hb
    exact H4 (by simpa [hb, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1)
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := ((-1) * 2 * n) + -1 * 2) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((-1) * 2 * n) * ((d * I.fn .sec (e + f * x)) ^ 2)⁻¹) 1
      (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .sec (e + f * x)) (e := ((-1) * 2 * n) + -1 * 2 + -1) (r :=
      P.pow (d * I.fn .sec (e + f * x)) ((-1) * 2 * n) * ((d * I.fn .sec (e + f * x)) ^ 3)⁻¹) 1
      (-3) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : b * f * (((-1) * 2 * n) + -1 * 2) ≠ 0 := by
    rw [show b * f * (((-1) * 2 * n) + -1 * 2) = (-2) * b * f * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H2)) (hn1)
  refine ⟨⟨⟨H6, hp1.1⟩, H8, hp2.1⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, H8, hp2.1⟩, hn2⟩, H4⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      ((-1) * 2 * n)) / I.fn .sec (e + f * x) ^ 2) (L.fn.tan_sq_sec (L.fn.sec_ne _ H6)) ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec
      (e + f * x)) ((-1) * 2 * n) * I.tan (e + f * x)) / (a * b * I.fn .sec (e + f * x) ^ 2)) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  have hn3 : ((-1) * 2 * n) + -1 * 2 ≠ 0 := by
    rw [show ((-1) * 2 * n) + -1 * 2 = (-2) * (n + 1) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) n = X3 at *
  generalize P.pow (d * X1) ((-1) * 2 * n) = X4 at *
  generalize eD1 : ((-1) * 2 * n) + -1 * 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then -2 else if s ∈ (["a", "d", "f", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionForComplexOrders, rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two,
    Complex.I_sq, Complex.one_mem_slitPlane, ComplexFunctions.sec, K.pow_neg_one, Complex.cpow_neg_one]

/-- Retain the power identity and the written divisors, not the routing tests. -/
def rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction with
  id := "integration.rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:9"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (-1))) (.int 0)] }

theorem rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.conditions rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.body rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.result rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders, rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, H2, hOrder⟩ := hc
  have hn2 : m + n + -1 * 1 ≠ 0 := by simpa using hOrder
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hd : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .sec (e + f * x)) (e := m + -1)
      (r := P.pow (d * I.fn .sec (e + f * x)) (m) * (d * I.fn .sec
      (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) n * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 := mul_ne_zero H2 hn2
  refine ⟨⟨⟨H6, H7⟩, H8, hp1.1⟩, ⟨⟨⟨⟨⟨H6, H7⟩, H8, hp1.1⟩, hn1⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      (m) * (n - 1))) / (((n - (m + 2 * n - 2) - 1)) * (a + b * I.tan
      (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  rw [show (n - (m + 2 * n - 2) - 1) = -1 * (m + n + -1 * 1) by ring]
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) n = X3 at *
  generalize P.pow (d * X1) (m) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : m + n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then 2 else if s ∈ (["a", "d", "f", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionForComplexOrders, rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two,
    Complex.I_sq, Complex.one_mem_slitPlane, ComplexFunctions.sec, K.pow_neg_one, Complex.cpow_neg_one]

end OSR.Rubi
