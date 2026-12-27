module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_02.StatedRules001To019
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting.body)
      rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting.result rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨(L.fn.tan_of _ H4), (L.fn.tan_of _ H4), pow_ne_zero _ (mul_ne_zero ((L.fn.cot_ne _ H5))
      (inv_ne_zero (H4)))⟩, ?_⟩
  have hx1 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H5)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting.heads rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting.heads rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_02Rule015FunctionTimesQuadraticBinomialInCotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting.body)
      rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting.result rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨(L.fn.cot_of _ H4), (L.fn.cot_of _ H4), pow_ne_zero _ (mul_ne_zero ((L.fn.tan_ne _ H5))
      (inv_ne_zero (H4)))⟩, ?_⟩
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H5)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting.heads rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting.heads rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_02Rule016FunctionTimesQuadraticBinomialInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting.conditions rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting.body rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting.result rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨H4, H4⟩, H4, mul_ne_zero ((L.fn.cot_ne _ H5)) (inv_ne_zero ((L.fn.tan_ne _ H4)))⟩, ?_⟩
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H4)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H5)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting.heads rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting.heads], fun E _ => rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting.heads rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting.heads], fun E _ => rubi04_07_02Rule017FunctionTimesLinearInTanAndCotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting.conditions rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting.body rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting.result rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "a" = a, env "b" = b, env "n" = n, env "B" = B, env "n1" = n1,
      env "C" = C, env "n2" = n2 at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨rfl, rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := I.tan (a + b * x)) (e := n + 1) (r := P.pow (I.tan
      (a + b * x)) n * I.tan (a + b * x)) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.tan (a + b * x)) (e := n + 2) (r := P.pow (I.tan
      (a + b * x)) n * I.tan (a + b * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H12, H9⟩, H12, H12⟩, ?_⟩
  ring

theorem rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting.heads rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting.heads], fun E _ => rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting.heads rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting.heads], fun E _ => rubi04_07_02Rule018FunctionTimesPowerSumInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting.conditions rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting.body rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting.result rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "a" = a, env "b" = b, env "n" = n, env "B" = B, env "n1" = n1,
      env "C" = C, env "n2" = n2 at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨rfl, rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := I.fn .cot (a + b * x)) (e := n + 1) (r := P.pow (I.fn .cot
      (a + b * x)) n * I.fn .cot (a + b * x)) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.fn .cot (a + b * x)) (e := n + 2) (r := P.pow (I.fn .cot
      (a + b * x)) n * I.fn .cot (a + b * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H12, H9⟩, H12, H12⟩, ?_⟩
  ring

theorem rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting.heads rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting.heads], fun E _ => rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting.heads rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting.heads], fun E _ => rubi04_07_02Rule019FunctionTimesPowerSumInCotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
