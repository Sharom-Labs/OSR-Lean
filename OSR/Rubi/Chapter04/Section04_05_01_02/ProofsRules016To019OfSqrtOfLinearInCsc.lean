module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules017To030WithPowersOfLinearInCscAndCsc
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.CosecantReduction
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.body)
      rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r :=
      P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1
      (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : f * (2 * ((k1 : 𝕜) / 2) + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * ((k1 : 𝕜) / 2) + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 =
        ((k1 : 𝕜) - 1) * f * I.root (a + b * I.fn .csc (e + f * x)) 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (hn1) (H3)) ((L.root_ne_zero H8 H6))
  have hn3 : b * (2 * ((k1 : 𝕜) / 2) + -1 * 1) ≠ 0 := by
    rw [show b * (2 * ((k1 : 𝕜) / 2) + -1 * 1) = ((k1 : 𝕜) - 1) * b by (field_simp <;> ring)]
    exact mul_ne_zero (hn1) (H2)
  refine ⟨⟨⟨H9, H8⟩, H9, hp1.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H5)), H9, hp1.1⟩, ⟨H9, H8⟩,
      hn2⟩, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H5)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ => H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * b * (a *
      (k1 : 𝕜) + b * I.fn .csc (e + f * x) * (k1 : 𝕜) - b * I.fn .csc (e + f * x))) /
      (((k1 : 𝕜) - 1) * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H5)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (a *
      (k1 : 𝕜) - 2 * a - b * I.fn .csc (e + f * x) * (k1 : 𝕜) + b * I.fn .csc (e + f * x))) /
      (((k1 : 𝕜) - 1) * b * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc
      (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (a *
      (k1 : 𝕜) - 2 * a + b * I.fn .csc (e + f * x) * (k1 : 𝕜) - 3 * b * I.fn .csc (e + f * x))) /
      (((k1 : 𝕜) - 1) * b * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H5)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 H6)
  have hn4 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (k1 : 𝕜) - 1 = 2 * ((k1 : 𝕜) / 2) + -1 * 1 by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.heads rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.heads rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.body)
      rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, ⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => H5 (by
    rw [show (k1 : 𝕜) / 2 = (k1 : 𝕜) * (1 / 2) by (field_simp <;> ring), h, zero_mul])
  have hn2 : f * ((k1 : 𝕜) / 2) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2) * I.root (a + b * I.fn .csc (e + f * x)) 2 = (f * (k1 : 𝕜) * I.root
        (a + b * I.fn .csc (e + f * x)) 2) / (2) by
        (generalize I.root (a + b * I.fn .csc (e + f * x)) 2 = X3 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (H3) (hn1)) ((L.root_ne_zero H9 H7))) (by norm_num)
  refine ⟨⟨⟨H10, H9⟩, H10, hp2.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H10, H11⟩, ⟨H10, H9⟩,
      hn2⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H5)⟩,
      ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H10 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H10 rfl, fun _ => H7⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * a * (a *
      (k1 : 𝕜) + 2 * a + b * I.fn .csc (e + f * x) * (k1 : 𝕜) + b * I.fn .csc (e + f * x)))) /
      ((k1 : 𝕜) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hs1 := L.root_sq _ H9
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (a * I.fn .csc
      (e + f * x) * (k1 : 𝕜) + a * I.fn .csc (e + f * x) - b * (k1 : 𝕜))) / (b * (k1 : 𝕜) * I.root
      (a + b * I.fn .csc (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.fn .csc
      (e + f * x) * (a * (k1 : 𝕜) + a + b * I.fn .csc (e + f * x) * (k1 : 𝕜))) / (b *
      (k1 : 𝕜) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 H7)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.heads rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.heads rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.body)
      rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.result rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H10 H11
  have hn2 : f * I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (d * I.fn .csc
      (e + f * x)) 2 ≠ 0 := by
    rw [show f * I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (d * I.fn .csc
        (e + f * x)) 2 = f * I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (d * I.fn .csc
        (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero H8 H6))) (H11)
  refine ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H5)), ⟨⟨H9, H8⟩, H9, H10⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H5)) rfl,
      ⟨fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ => H6⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl,
      fun _ => hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((a ^ 2) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root
      (d * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H5)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((-1) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (d * I.fn .csc
      (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((I.fn .csc (e + f * x) ^ 2) / (I.root (a + b * I.fn .csc
      (e + f * x)) 2 * I.root (d * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc
      (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H5)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 H6)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (d * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.heads rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.heads rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm
    .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

end

end OSR.Rubi
