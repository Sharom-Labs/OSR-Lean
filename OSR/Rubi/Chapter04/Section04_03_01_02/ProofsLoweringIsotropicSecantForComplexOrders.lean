module

public import OSR.Rubi.Chapter04.Section04_03_01_02.ProofsRules011To015OfSecPowerAndPowerOfLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Retain the power identity and the written divisors, not the routing tests. -/
def rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionNondegenerate with
  id := "integration.rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:15"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n"))) (.int 0)] }

theorem rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.conditions rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.body
        rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.result rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders, rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionNondegenerate, rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction,  rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, H2, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hd : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have H5 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1
    exact (L.pow.ne_zero _ _ H10) (by simp [ha, hb])
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := m + -1 * 2) (r := P.pow
      (d * I.fn .sec (e + f * x)) m * ((d * I.fn .sec (e + f * x)) ^ 2)⁻¹) 1
      (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .sec (e + f * x)) (e := m + -1 * 2 + -1) (r :=
      P.pow (d * I.fn .sec (e + f * x)) m * ((d * I.fn .sec (e + f * x)) ^ 3)⁻¹) 1
      (-3) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + 2) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x)) ^ 2) 1 2 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H7, hp1.1⟩, H9, hp5.1⟩, ⟨⟨⟨⟨⟨H7, hp1.1⟩, H9, hp2.1⟩, mul_ne_zero (mul_ne_zero (H5)
      (H2)) (H6)⟩, mul_ne_zero (pow_ne_zero _ (H5)) (H6)⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H7 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H9 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      m) / I.fn .sec (e + f * x) ^ 2) (L.fn.tan_sq_sec (L.fn.sec_ne _ H7)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      m * ((2 * m) - 4))) / (b ^ 2 * I.fn .sec (e + f * x) ^ 2 * (4 * n +
      (2 * m)))) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H7)
  rw [show 4 * n + (2 * m) = 2 * (m + 2 * n) by ring]
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (d * X1) m = X3 at *
  generalize P.pow (a + b * X2) n = X4 at *
  generalize eD1 : m + 2 * n = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then 2 else if s ∈ (["a", "d", "f", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionForComplexOrders, rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionNondegenerate, rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two,
    Complex.I_sq, Complex.one_mem_slitPlane, ComplexFunctions.sec, K.pow_neg_one]

/-- Retain the power identity and the written divisors, not the routing tests. -/
def rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction with
  id := "integration.rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:16"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (-1))) (.int 0)] }

theorem rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.conditions rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.body rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.result rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders, rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, H3, hOrder⟩ := hc
  have H1 : m + n + -1 * 1 ≠ 0 := by simpa using hOrder
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hd : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have H4 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1
    exact (L.pow.ne_zero _ _ H9) (by simp [ha, hb])
  have H5 : b ≠ 0 := by
    intro hb
    exact H4 (by simpa [hb, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1)
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := m + -1 * 2) (r := P.pow
      (d * I.fn .sec (e + f * x)) m * ((d * I.fn .sec (e + f * x)) ^ 2)⁻¹) 1
      (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + 1) (r := P.pow
      (a + b * I.tan (e + f * x)) n * (a + b * I.tan (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .sec (e + f * x)) (e := m + -1 * 2 + -1) (r :=
      P.pow (d * I.fn .sec (e + f * x)) m * ((d * I.fn .sec (e + f * x)) ^ 3)⁻¹) 1
      (-3) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H8, hp2.1⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, H8, hp2.1⟩, mul_ne_zero (mul_ne_zero (H5)
      (H3)) (H1)⟩, mul_ne_zero (H4) (H1)⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H6 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec
      (e + f * x)) m) / I.fn .sec (e + f * x) ^ 2) (L.fn.tan_sq_sec
      (L.fn.sec_ne _ H6)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec
      (e + f * x)) m * I.tan (e + f * x) * ((2 * m) - 4)) / (a * b * I.fn .sec
      (e + f * x) ^ 2 * ((2 * m) + (2 * n) - 2))) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  rw [show (2 * m) + (2 * n) - 2 = 2 * (m + n + -1 * 1) by ring]
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (d * X1) m = X3 at *
  generalize P.pow (a + b * X2) n = X4 at *
  generalize eD1 : m + n + -1 * 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then 2 else if s ∈ (["a", "d", "f", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionForComplexOrders, rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two,
    Complex.I_sq, Complex.one_mem_slitPlane, ComplexFunctions.sec, K.pow_neg_one]

/-- Retain the power identity and the written divisors, not the routing tests. -/
def rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders : CalculusRule := { rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction with
  id := "integration.rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:17"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n"))) (.int 0)] }

theorem rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.conditions rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.body rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.result rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders, rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, H3, H1⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hd : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have H5 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1
    exact (L.pow.ne_zero _ _ H10) (by simp [ha, hb])
  have H6 : b ≠ 0 := by
    intro hb
    exact H5 (by simpa [hb, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1)
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := m + -1) (r := P.pow
      (d * I.fn .sec (e + f * x)) m * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) n * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + 1) (r := P.pow
      (a + b * I.tan (e + f * x)) n * (a + b * I.tan (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H7, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, H10⟩, mul_ne_zero (mul_ne_zero (H6) (H3)) (H1)⟩,
      mul_ne_zero (H5) (H1)⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H9 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec
      (e + f * x)) m * (a ^ 2 + b ^ 2) * ((2 * m) + (2 * n))) / (a * ((2 * m) + 2 *
      (2 * n)) * (a + b * I.tan (e + f * x)))) (L.fn.tan_sq_sec (L.fn.sec_ne _ H7)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec
      (e + f * x)) m * (a * I.tan (e + f * x) * (2 * m) + b * I.fn .sec
      (e + f * x) ^ 2 * (2 * m) + b * I.fn .sec (e + f * x) ^ 2 * (2 * n) - b * (2 * m) - b *
      (2 * n))) / (a * b * ((2 * m) + 2 * (2 * n)) * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H7)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  rw [show (2 * m) + 2 * (2 * n) = 2 * (m + 2 * n) by ring]
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (d * X1) m = X3 at *
  generalize P.pow (a + b * X2) n = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : m + 2 * n = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_complex : rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders_instance_complex :
    let r := rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "m" then 2 else if s ∈ (["a", "d", "f", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionForComplexOrders, rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two,
    Complex.I_sq, Complex.one_mem_slitPlane, ComplexFunctions.sec, K.pow_neg_one]

end OSR.Rubi
