module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_03.StatedRules001To024
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.conditions rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.body rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.result rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hp1 := L.shift (v := I.fn .sec (a + b * x)) (e := n + 1) (r := P.pow (I.fn .sec
      (a + b * x)) n * I.fn .sec (a + b * x)) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.fn .sec (a + b * x)) (e := n + 2) (r := P.pow (I.fn .sec
      (a + b * x)) n * I.fn .sec (a + b * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H12, H9⟩, H12, H12⟩, ?_⟩
  ring

theorem rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.heads rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.heads], fun E _ => rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.heads rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.heads], fun E _ => rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.conditions rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.body rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.result rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hp1 := L.shift (v := I.fn .csc (a + b * x)) (e := n + 1) (r := P.pow (I.fn .csc
      (a + b * x)) n * I.fn .csc (a + b * x)) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.fn .csc (a + b * x)) (e := n + 2) (r := P.pow (I.fn .csc
      (a + b * x)) n * I.fn .csc (a + b * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H12, H9⟩, H12, H12⟩, ?_⟩
  ring

theorem rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.heads rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.heads], fun E _ => rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.heads rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.heads], fun E _ => rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.body)
      rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.result rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨⟨(L.fn.sec_of _ hF), (L.fn.sec_of _ hF)⟩, (L.fn.sec_of _ hF), pow_ne_zero _ (inv_ne_zero
      (hF))⟩, ?_⟩
  generalize I.cos (a + b * x) = X1 at *
  field_simp
  ring

theorem rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.heads rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.heads rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.body)
      rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.result rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨⟨(L.fn.csc_of _ hF), (L.fn.csc_of _ hF)⟩, (L.fn.csc_of _ hF), pow_ne_zero _ (inv_ne_zero
      (hF))⟩, ?_⟩
  generalize I.sin (a + b * x) = X1 at *
  field_simp
  ring

theorem rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.heads rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.heads rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.body)
      rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.result rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨(L.fn.sec_of _ hF), (L.fn.sec_of _ hF), pow_ne_zero _ (inv_ne_zero (hF))⟩, ?_⟩
  generalize I.cos (a + b * x) = X1 at *
  field_simp
  ring

theorem rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.heads rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.heads rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.body)
      rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.result rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨(L.fn.csc_of _ hF), (L.fn.csc_of _ hF), pow_ne_zero _ (inv_ne_zero (hF))⟩, ?_⟩
  generalize I.sin (a + b * x) = X1 at *
  field_simp
  ring

theorem rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.heads rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.heads rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

end OSR.Rubi
