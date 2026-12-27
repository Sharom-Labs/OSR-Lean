module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Cosecant-weighted affine powers, with arbitrary exponents. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #5: lower the second affine exponent on the written domain. -/
def rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction with
  id := "integration.rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.body rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.result rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors, rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, H1, H2⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have H3 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq2
    exact L.pow.ne_zero _ _ H11 (by simp [ha, hb])
  have H4 : b ≠ 0 := by
    intro hb
    exact H3 (by simpa [hb] using hq2)
  obtain rfl : c = -(a * d) / b := (eq_div_iff H4).2 (by linear_combination hq1)
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1)
      (r := P.pow (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹)
      1 (-1) H11 rfl (by push_cast; ring) (by simp [zpow_neg])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1 * 1)
      (r := P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc (e + f * x))⁻¹)
      1 (-1) H13 rfl (by push_cast; ring) (by simp [zpow_neg])
  have hp3 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1 * 1 + -1)
      (r := P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * ((-(a * d) / b + d * I.fn .csc (e + f * x)) ^ 2)⁻¹)
      1 (-2) H13 rfl (by push_cast; ring) (by simp [zpow_neg])
  have hp4 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1)
      (r := P.pow (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x)))
      1 (1) H11 rfl (by push_cast; ring) (by simp [zpow_neg])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨H12, H12, hp4.1⟩, H12, hp2.1⟩,
    ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H9)), H12, H11⟩, H12, hp2.1⟩,
      mul_ne_zero (mul_ne_zero H4 H2) H1⟩, mul_ne_zero H4 H1⟩,
    ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H9)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H12 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H12 rfl⟩, ?_⟩
  have hx1 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn1 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have htrig := L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H9)
  generalize I.fn .csc (e + f * x) = S at *
  generalize I.fn .cot (e + f * x) = T at *
  generalize P.pow (-(a * d) / b + d * S) n = Q at *
  generalize P.pow (a + b * S) m = U at *
  have hd : d ≠ 0 := fun h => hx2 (by simp [h])
  generalize eV : -(a * d) / b + d * S = V at *
  generalize eW : a + b * S = W at *
  field_simp
  subst eV eW
  field_simp
  clear * - htrig hq2
  grind (ringSteps := 300000)

theorem rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


/-- #6: lower the second affine exponent on the written domain. -/
def rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReduction with
  id := "integration.rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.var "m") (.var "n")) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.body rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.result rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors, rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, H1, H2⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have H3 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq2
    exact L.pow.ne_zero _ _ H11 (by simp [ha, hb])
  have H4 : b ≠ 0 := by
    intro hb
    exact H3 (by simpa [hb] using hq2)
  obtain rfl : c = -(a * d) / b := (eq_div_iff H4).2 (by linear_combination hq1)
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1)
      (r := P.pow (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹)
      1 (-1) H11 rfl (by push_cast; ring) (by simp [zpow_neg])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1 * 1)
      (r := P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc (e + f * x))⁻¹)
      1 (-1) H13 rfl (by push_cast; ring) (by simp [zpow_neg])
  have hp3 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1 * 1 + -1)
      (r := P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * ((-(a * d) / b + d * I.fn .csc (e + f * x)) ^ 2)⁻¹)
      1 (-2) H13 rfl (by push_cast; ring) (by simp [zpow_neg])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H12, H12, H11⟩, H12, hp2.1⟩,
    ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H9)), H12, H11⟩, H12, hp2.1⟩,
      mul_ne_zero H2 H1⟩, H1⟩,
    ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H9)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H12 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H12 rfl⟩, ?_⟩
  have hx1 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn1 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have htrig := L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H9)
  generalize I.fn .csc (e + f * x) = S at *
  generalize I.fn .cot (e + f * x) = T at *
  generalize P.pow (-(a * d) / b + d * S) n = Q at *
  generalize P.pow (a + b * S) m = U at *
  have hd : d ≠ 0 := fun h => hx2 (by simp [h])
  generalize eV : -(a * d) / b + d * S = V at *
  generalize eW : a + b * S = W at *
  field_simp
  subst eV eW
  field_simp
  clear * - htrig hq2
  grind (ringSteps := 300000)

theorem rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule006CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


/-- #8: lower the second affine exponent on the written domain. -/
def rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction with
  id := "integration.rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.body rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.result rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.integrals :=
  rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_of_laws L

theorem rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


/-- #7: lower the affine exponent while leaving the written root divisor. -/
def rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction with
  id := "integration.rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
    .ne (.var "f") (.int 0)] }


theorem rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors.body rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors.result
        rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors, rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨hq1, hq2, horder, hf⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H10 H11
  have hb : b ≠ 0 := by
    intro hb0
    have ha0 : a = 0 := by simpa [hb0] using hq2
    exact hn1 (by simp [ha0, hb0])
  obtain rfl : c = -(a * d) / b := (eq_div_iff hb).2 (by linear_combination hq1)
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1 * 1)
    (r := P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc (e + f * x))⁻¹)
    1 (-1) H8 rfl (by push_cast; ring) (by simp [zpow_neg])
  have hp3 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1 * 1 + -1)
    (r := P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * ((-(a * d) / b + d * I.fn .csc (e + f * x)) ^ 2)⁻¹)
    1 (-2) H8 rfl (by push_cast; ring) (by simp [zpow_neg])
  simp only [hp2.2, hp3.2, and_true]
  have hn4 := mul_ne_zero (mul_ne_zero hf horder) H11
  refine ⟨⟨⟨H9, H9, hp2.1⟩, ⟨H9, H10⟩, H11⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H9, hp2.1⟩,
      ⟨H9, H10⟩, hn4⟩, horder⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ => hn1⟩, ?_⟩
  have hV := L.pow.ne_zero _ _ H8
  have hRoot := L.root_sq _ H10
  have htrig := L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)
  generalize I.fn .csc (e + f * x) = S at *
  generalize I.fn .cot (e + f * x) = T at *
  generalize I.root (a + b * S) 2 = R at *
  generalize P.pow (-(a * d) / b + d * S) n = Q at *
  generalize eV : -(a * d) / b + d * S = V at *
  have hN : 2 * n + -1 ≠ 0 := by simpa only [mul_one] using horder
  field_simp [hN]
  subst eV
  field_simp [hN]
  clear * - htrig hq2 hRoot
  grind (ringSteps := 300000)

theorem rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
