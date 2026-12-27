module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules017To030WithPowersOfLinearInCscAndCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.CosecantReduction
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Cosecant recurrences with square roots and unrestricted powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written recurrence without order and half-integrality selection tests. -/
def rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction with
  id := "integration.rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int (-1))) (.int 0)] }

/-- This recurrence uses no added heads. -/
noncomputable def rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.body)
      rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.result rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions, rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨hq1, H2, H3, hn⟩ := hc
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1 + -1) (r :=
      P.pow (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1
      (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 2 * n - 1 ≠ 0 := fun h => hn (by linear_combination h)
  have hn2 : f * (2 * n + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 =
        ((2 * n) - 1) * f * I.root (a + b * I.fn .csc (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H3)) ((L.root_ne_zero H8 H6))
  have hn3 : b * (2 * n + -1 * 1) ≠ 0 := by
    rw [show b * (2 * n + -1 * 1) = ((2 * n) - 1) * b by ring]
    exact mul_ne_zero (hn1) (H2)
  refine ⟨⟨⟨H9, H8⟩, H9, hp1.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H5)), H9, hp1.1⟩, ⟨H9, H8⟩,
      hn2⟩, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H5)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ => H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) n * b * (a *
      (2 * n) + b * I.fn .csc (e + f * x) * (2 * n) - b * I.fn .csc (e + f * x))) /
      (((2 * n) - 1) * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H5)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) n * (a *
      (2 * n) - 2 * a - b * I.fn .csc (e + f * x) * (2 * n) + b * I.fn .csc (e + f * x))) /
      (((2 * n) - 1) * b * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc
      (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) n * (a *
      (2 * n) - 2 * a + b * I.fn .csc (e + f * x) * (2 * n) - 3 * b * I.fn .csc (e + f * x))) /
      (((2 * n) - 1) * b * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H5)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 H6)
  have hn4 : 2 * n + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (2 * n) - 1 = 2 * n + -1 * 1 by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : 2 * n + -1 * 1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  have hd := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H10)).1
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions .real :=
  by
    refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads], fun E _ => ⟨?_, ?_⟩⟩
    · apply excludedPointsAreIsolatedForAllExponents_cosecant_sum (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide) (by decide)
      intro env hc
      have hb : env "b" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
      have hf : env "f" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
      have hq := hc _ (List.mem_of_getElem? (i := 0) rfl)
      refine ⟨?_, hf⟩
      intro ha
      simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ha, hb] at hq
      simp [(InterpretationLaws.realWithHeads E).pow.pow_two, hb] at hq
    · exact (rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _

theorem rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  by
    refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads], fun E _ => ⟨?_, ?_⟩⟩
    · apply excludedPointsAreIsolatedForAllExponents_cosecant_sum (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide) (by decide) (by decide)
      intro env hc
      have hb : env "b" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
      have hf : env "f" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
      have hq := hc _ (List.mem_of_getElem? (i := 0) rfl)
      refine ⟨?_, hf⟩
      intro ha
      simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ha, hb] at hq
      simp [(InterpretationLaws.complexWithHeads E).pow.pow_two, hb] at hq
    · exact (rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _

/-- The written recurrence without order and half-integrality selection tests. -/
def rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction with
  id := "integration.rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

/-- This recurrence uses no added heads. -/
noncomputable def rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.body)
      rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.result rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions, rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨hq1, H2, H3, hn⟩ := hc
  obtain ⟨⟨H6, H7⟩, ⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * (d * I.fn .csc (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 2 * n ≠ 0 := mul_ne_zero (by norm_num) hn
  have hn2 : f * n * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero H3 hn) (L.root_ne_zero H9 H7)
  refine ⟨⟨⟨H10, H9⟩, H10, hp2.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H10, H11⟩, ⟨H10, H9⟩,
      hn2⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) ((mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H11)).1)) (hn)⟩,
      ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H10 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H10 rfl, fun _ => H7⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) n * a * (a *
      (2 * n) + 2 * a + b * I.fn .csc (e + f * x) * (2 * n) + b * I.fn .csc (e + f * x)))) /
      ((2 * n) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hs1 := L.root_sq _ H9
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) n * (a * I.fn .csc
      (e + f * x) * (2 * n) + a * I.fn .csc (e + f * x) - b * (2 * n))) / (b * (2 * n) * I.root
      (a + b * I.fn .csc (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) n * I.fn .csc
      (e + f * x) * (a * (2 * n) + a + b * I.fn .csc (e + f * x) * (2 * n))) / (b *
      (2 * n) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 H7)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  have hd := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H11)).1
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions .real :=
  by
    refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads], fun E _ => ⟨?_, ?_⟩⟩
    · apply excludedPointsAreIsolatedForAllExponents_cosecant_sum (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide) (by decide)
      intro env hc
      have hb : env "b" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
      have hf : env "f" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
      have hq := hc _ (List.mem_of_getElem? (i := 0) rfl)
      refine ⟨?_, hf⟩
      intro ha
      simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ha, hb] at hq
      simp [(InterpretationLaws.realWithHeads E).pow.pow_two, hb] at hq
    · exact (rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _

theorem rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  by
    refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads], fun E _ => ⟨?_, ?_⟩⟩
    · apply excludedPointsAreIsolatedForAllExponents_cosecant_sum (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide) (by decide) (by decide)
      intro env hc
      have hb : env "b" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
      have hf : env "f" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
      have hq := hc _ (List.mem_of_getElem? (i := 0) rfl)
      refine ⟨?_, hf⟩
      intro ha
      simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ha, hb] at hq
      simp [(InterpretationLaws.complexWithHeads E).pow.pow_two, hb] at hq
    · exact (rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _

/-- The written recurrence without order and half-integrality selection tests. -/
def rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction with
  id := "integration.rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.conditions rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.body rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.result rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions, rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨H4, hn⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))) 1 H7
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * (d * I.fn .csc (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : 2 * n ≠ 0 := mul_ne_zero (by norm_num) hn
  have hn3 : f * n ≠ 0 := mul_ne_zero H4 hn
  have hn4 : 2 * d * n ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ((mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H9)).1)) hn
  refine ⟨⟨⟨⟨H8, hp3.1⟩, ⟨H8, hr1⟩, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))⟩, H8, H8⟩,
      ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H8, hr1⟩, H8, H9⟩, hn3⟩, hn4⟩,
      ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) n * a * I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a * (2 * n) + 2 * a + b * I.fn .csc (e + f * x) *
      (2 * n) + 3 * b * I.fn .csc (e + f * x)))) / ((2 * n) * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) n * I.fn .csc
      (e + f * x) * (a ^ 2 * I.fn .csc (e + f * x) * (2 * n) + 2 * a ^ 2 * I.fn .csc
      (e + f * x) + a * b * I.fn .csc (e + f * x) ^ 2 * (2 * n) + 3 * a * b * I.fn .csc
      (e + f * x) ^ 2 + a * b * (2 * n) - a * b + b ^ 2 * I.fn .csc (e + f * x) * (2 * n)))) /
      ((2 * n) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc
      (e + f * x)))) hs1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx3 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  have hd := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H9)).1
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
