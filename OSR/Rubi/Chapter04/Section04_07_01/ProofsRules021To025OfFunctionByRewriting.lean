module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_01.StatedRules001To026
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.conditions rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.body rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.result rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨pow_ne_zero _ ((L.fn.csc_ne _ hF)), ?_⟩
  refine eq_of_eq_add_mul_sub ((-(C * I.fn .csc (a + b * x) * u * (I.fn .csc (a + b * x) * I.sin
      (a + b * x) + 1))) / I.sin (a + b * x) ^ 2) (L.fn.sin_csc (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero hF)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ hF)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.heads rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.heads], fun E _ => rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.heads rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.heads], fun E _ => rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.conditions rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.body rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.result rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨pow_ne_zero _ ((L.fn.sec_ne _ hF)), ?_⟩
  refine eq_of_eq_add_mul_sub ((-(C * I.fn .sec (a + b * x) * u * (I.cos (a + b * x) * I.fn .sec
      (a + b * x) + 1))) / I.cos (a + b * x) ^ 2) (L.fn.cos_eq_inv_sec (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ hF)
  have hx2 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero hF)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.heads rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.heads], fun E _ => rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.heads rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.heads], fun E _ => rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.conditions rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.body rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.result rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨(L.fn.csc_ne _ hF), ?_⟩
  refine eq_of_eq_add_mul_sub ((-(C * I.fn .csc (a + b * x) * u)) / I.sin (a + b * x)) (L.fn.sin_csc
      (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero hF)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ hF)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.fn .csc (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.heads rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.heads], fun E _ => rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.heads rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.heads], fun E _ => rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.conditions rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.body rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.result rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨(L.fn.sec_ne _ hF), ?_⟩
  refine eq_of_eq_add_mul_sub ((-(C * I.fn .sec (a + b * x) * u)) / I.cos (a + b * x)) (L.fn.cos_eq_inv_sec
      (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ hF)
  have hx2 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero hF)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.fn .sec (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.heads rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.heads], fun E _ => rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.heads rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.heads], fun E _ => rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.conditions rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.body rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.result rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := I.sin (a + b * x)) (e := n + 1) (r := P.pow (I.sin
      (a + b * x)) n * I.sin (a + b * x)) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.sin (a + b * x)) (e := n + 2) (r := P.pow (I.sin
      (a + b * x)) n * I.sin (a + b * x) ^ 2) 1 2 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨H8, ?_⟩
  ring

theorem rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.heads rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.heads], fun E _ => rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.heads rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.heads], fun E _ => rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
