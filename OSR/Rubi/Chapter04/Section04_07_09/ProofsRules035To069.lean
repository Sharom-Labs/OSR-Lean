module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules023To069
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated.conditions rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated.body rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated.result rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "u2" = u2, env "u3" = u3, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  exact ⟨H1, H2⟩

theorem rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated.heads rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated.heads], fun E _ => rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated.heads rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated.heads], fun E _ => rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated.conditions rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated.body rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated.result rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "u2" = u2, env "u3" = u3, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  exact ⟨H1, H2⟩

theorem rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated.heads rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated.heads], fun E _ => rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated.heads rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated.heads], fun E _ => rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting.conditions rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting.body rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting.result rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  have hdF : I.ext.fnDefined "F" [c + d * x] := hF.1.2.1
  simp only [hdF, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "F" [c + d * x] = F at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := F) (e := (k2 : 𝕜)) (r := F ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : b + a * I.cos (c + d * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.cos
      (c + d * x) = 0 => (L.fn.add_mul_cos_ne_zero_of_sec (a := a) (b := b) (u := c + d * x)
      (L.fn.sec_ne _ H9) H10) (by linear_combination h)) (by linear_combination h)
  refine ⟨⟨⟨hp1.1, hp2.1⟩, hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((F ^ k2 * (e + f * x) ^ k1 * b * I.fn .sec (c + d * x)) /
      ((a + b * I.fn .sec (c + d * x)) * (a * I.cos (c + d * x) + b))) (L.fn.cos_eq_inv_sec (c + d * x)) ?_
  have hx1 : I.fn .sec (c + d * x) ≠ 0 := (L.fn.sec_ne_zero H9)
  rw [show a * I.cos (c + d * x) + b = b + a * I.cos (c + d * x) by ring]
  generalize (e + f * x) ^ k1 = X1 at *
  generalize F ^ k2 = X2 at *
  generalize I.fn .sec (c + d * x) = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : b + a * X4 = D1 at *
  generalize eD2 : a + b * X3 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting.heads rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting.heads], fun E _ => rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting.heads rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting.heads], fun E _ => rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting.conditions rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting.body rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting.result rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  have hdF : I.ext.fnDefined "F" [c + d * x] := hF.1.2.1
  simp only [hdF, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "F" [c + d * x] = F at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := F) (e := (k2 : 𝕜)) (r := F ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : b + a * I.sin (c + d * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.sin
      (c + d * x) = 0 => (L.fn.add_mul_sin_ne_zero_of_csc (a := a) (b := b) (u := c + d * x)
      (L.fn.csc_ne _ H9) H10) (by linear_combination h)) (by linear_combination h)
  refine ⟨⟨⟨hp1.1, hp2.1⟩, hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((F ^ k2 * (e + f * x) ^ k1 * b * I.fn .csc (c + d * x)) /
      ((a + b * I.fn .csc (c + d * x)) * (a * I.sin (c + d * x) + b))) (L.fn.sin_csc (c + d * x)) ?_
  have hx1 : I.fn .csc (c + d * x) ≠ 0 := (L.fn.csc_ne_zero H9)
  rw [show a * I.sin (c + d * x) + b = b + a * I.sin (c + d * x) by ring]
  generalize (e + f * x) ^ k1 = X1 at *
  generalize F ^ k2 = X2 at *
  generalize I.fn .csc (c + d * x) = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize eD1 : b + a * X4 = D1 at *
  generalize eD2 : a + b * X3 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting.heads rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting.heads], fun E _ => rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting.heads rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting.heads], fun E _ => rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting.conditions rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting.body rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting.result rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p, env "a" = a,
      env "b" = b, env "c" = c, env "d" = d at *
  have hdF : I.ext.fnDefined "F" [c + d * x] := hF.1.1.2.1
  have hdG : I.ext.fnDefined "G" [c + d * x] := hF.1.2.1
  simp only [hdF, hdG, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "F" [c + d * x] = F at *
  generalize I.ext.fn "G" [c + d * x] = G at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := F) (e := (k2 : 𝕜)) (r := F ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := G) (e := (k3 : 𝕜)) (r := G ^ k3) k3 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : b + a * I.cos (c + d * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.cos
      (c + d * x) = 0 => (L.fn.add_mul_cos_ne_zero_of_sec (a := a) (b := b) (u := c + d * x)
      (L.fn.sec_ne _ H11) H12) (by linear_combination h)) (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((F ^ k2 * G ^ k3 * (e + f * x) ^ k1 * b * I.fn .sec (c + d * x)) /
      ((a + b * I.fn .sec (c + d * x)) * (a * I.cos (c + d * x) + b))) (L.fn.cos_eq_inv_sec (c + d * x)) ?_
  have hx1 : I.fn .sec (c + d * x) ≠ 0 := (L.fn.sec_ne_zero H11)
  rw [show a * I.cos (c + d * x) + b = b + a * I.cos (c + d * x) by ring]
  generalize (e + f * x) ^ k1 = X1 at *
  generalize F ^ k2 = X2 at *
  generalize G ^ k3 = X3 at *
  generalize I.fn .sec (c + d * x) = X4 at *
  generalize I.cos (c + d * x) = X5 at *
  generalize eD1 : b + a * X5 = D1 at *
  generalize eD2 : a + b * X4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting.heads rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting.heads], fun E _ => rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting.heads rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting.heads], fun E _ => rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting.conditions rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting.body rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting.result rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p, env "a" = a,
      env "b" = b, env "c" = c, env "d" = d at *
  have hdF : I.ext.fnDefined "F" [c + d * x] := hF.1.1.2.1
  have hdG : I.ext.fnDefined "G" [c + d * x] := hF.1.2.1
  simp only [hdF, hdG, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "F" [c + d * x] = F at *
  generalize I.ext.fn "G" [c + d * x] = G at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := F) (e := (k2 : 𝕜)) (r := F ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := G) (e := (k3 : 𝕜)) (r := G ^ k3) k3 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : b + a * I.sin (c + d * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.sin
      (c + d * x) = 0 => (L.fn.add_mul_sin_ne_zero_of_csc (a := a) (b := b) (u := c + d * x)
      (L.fn.csc_ne _ H11) H12) (by linear_combination h)) (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((F ^ k2 * G ^ k3 * (e + f * x) ^ k1 * b * I.fn .csc (c + d * x)) /
      ((a + b * I.fn .csc (c + d * x)) * (a * I.sin (c + d * x) + b))) (L.fn.sin_csc (c + d * x)) ?_
  have hx1 : I.fn .csc (c + d * x) ≠ 0 := (L.fn.csc_ne_zero H11)
  rw [show a * I.sin (c + d * x) + b = b + a * I.sin (c + d * x) by ring]
  generalize (e + f * x) ^ k1 = X1 at *
  generalize F ^ k2 = X2 at *
  generalize G ^ k3 = X3 at *
  generalize I.fn .csc (c + d * x) = X4 at *
  generalize I.sin (c + d * x) = X5 at *
  generalize eD1 : b + a * X5 = D1 at *
  generalize eD2 : a + b * X4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting.heads rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting.heads], fun E _ => rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting.heads rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting.heads], fun E _ => rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.conditions rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.body rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.result rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
  obtain ⟨Hg1, H1⟩ := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := I.sin w * (I.cos w)⁻¹) (e := n + -1 * 1) (r := P.pow (I.sin w *
      (I.cos w)⁻¹) n * (I.sin w * (I.cos w)⁻¹)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H2, hp1.1⟩, (L.fn.sec_of _ (L.fn.tan_ne _ H2)), H2, hp1.1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.sin w * (I.cos w)⁻¹) n * I.cos k)) / I.sin w)
      (L.fn.cos_sq_eq w) ?_
  have hx1 : I.cos w ≠ 0 := (L.fn.tan_ne _ H2)
  have hn1 : I.sin w ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
    rw [show I.sin w * (I.cos w)⁻¹ = I.sin w * (1 / I.cos w) by
        (generalize I.sin w = X2 at *; generalize I.cos w = X1 at *; field_simp <;> ring), h,
          zero_mul])
  generalize I.cos w = X1 at *
  generalize I.sin w = X2 at *
  generalize P.pow (X2 * X1⁻¹) n = X3 at *
  generalize I.cos k = X4 at *
  generalize I.sin k = X5 at *
  field_simp
  ring

theorem rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.conditions rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.body rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.result rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
  obtain ⟨Hg1, H1⟩ := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := I.cos w * (I.sin w)⁻¹) (e := n + -1 * 1) (r := P.pow (I.cos w *
      (I.sin w)⁻¹) n * (I.cos w * (I.sin w)⁻¹)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H2, hp1.1⟩, (L.fn.csc_of _ (L.fn.cot_ne _ H2)), H2, hp1.1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.cos w * (I.sin w)⁻¹) n * I.cos k)) / I.cos w)
      (L.fn.cos_sq_eq w) ?_
  have hx1 : I.sin w ≠ 0 := (L.fn.cot_ne _ H2)
  have hn1 : I.cos w ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
    rw [show I.cos w * (I.sin w)⁻¹ = I.cos w * (1 / I.sin w) by
        (generalize I.cos w = X2 at *; generalize I.sin w = X1 at *; field_simp <;> ring), h,
          zero_mul])
  generalize I.sin w = X1 at *
  generalize I.cos w = X2 at *
  generalize P.pow (X2 * X1⁻¹) n = X3 at *
  generalize I.cos k = X4 at *
  generalize I.sin k = X5 at *
  field_simp
  ring

theorem rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.conditions rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.body rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.result rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
  obtain ⟨Hg1, H1⟩ := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := I.cos w * (I.sin w)⁻¹) (e := n + -1 * 1) (r := P.pow (I.cos w *
      (I.sin w)⁻¹) n * (I.cos w * (I.sin w)⁻¹)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H2, hp1.1⟩, (L.fn.csc_of _ (L.fn.cot_ne _ H2)), H2, hp1.1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.cos w * (I.sin w)⁻¹) n * I.sin k)) / I.cos w)
      (L.fn.cos_sq_eq w) ?_
  have hx1 : I.sin w ≠ 0 := (L.fn.cot_ne _ H2)
  have hn1 : I.cos w ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
    rw [show I.cos w * (I.sin w)⁻¹ = I.cos w * (1 / I.sin w) by
        (generalize I.cos w = X2 at *; generalize I.sin w = X1 at *; field_simp <;> ring), h,
          zero_mul])
  generalize I.sin w = X1 at *
  generalize I.cos w = X2 at *
  generalize P.pow (X2 * X1⁻¹) n = X3 at *
  generalize I.cos k = X4 at *
  generalize I.sin k = X5 at *
  field_simp
  ring

theorem rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.conditions rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.body rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.result rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
  obtain ⟨Hg1, H1⟩ := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := I.sin w * (I.cos w)⁻¹) (e := n + -1 * 1) (r := P.pow (I.sin w *
      (I.cos w)⁻¹) n * (I.sin w * (I.cos w)⁻¹)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H2, hp1.1⟩, (L.fn.sec_of _ (L.fn.tan_ne _ H2)), H2, hp1.1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (I.sin w * (I.cos w)⁻¹) n * I.sin k) / I.sin w)
      (L.fn.cos_sq_eq w) ?_
  have hx1 : I.cos w ≠ 0 := (L.fn.tan_ne _ H2)
  have hn1 : I.sin w ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
    rw [show I.sin w * (I.cos w)⁻¹ = I.sin w * (1 / I.cos w) by
        (generalize I.sin w = X2 at *; generalize I.cos w = X1 at *; field_simp <;> ring), h,
          zero_mul])
  generalize I.cos w = X1 at *
  generalize I.sin w = X2 at *
  generalize P.pow (X2 * X1⁻¹) n = X3 at *
  generalize I.cos k = X4 at *
  generalize I.sin k = X5 at *
  field_simp
  ring

theorem rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.conditions rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.body rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.result rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
  obtain ⟨Hg1, H1⟩ := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := I.fn .sec w) (e := n + -1 * 1) (r := P.pow (I.fn .sec w) n *
      (I.fn .sec w)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨(L.fn.tan_of _ (L.fn.sec_ne _ H2)), H2, hp1.1⟩, H2, hp1.1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (I.fn .sec w) n * I.cos k) / I.fn .sec w) (L.fn.tan_eq_sin_mul_sec w) ?_
  refine eq_of_eq_add_mul_sub (-(P.pow (I.fn .sec w) n * I.sin k)) (L.fn.cos_eq_inv_sec w) ?_
  have hx1 : I.fn .sec w ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize I.fn .sec w = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize I.sin w = X3 at *
  generalize I.cos k = X4 at *
  generalize I.cos w = X5 at *
  generalize I.sin k = X6 at *
  generalize I.tan w = X7 at *
  field_simp
  ring

theorem rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.conditions rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.body rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.result rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
  obtain ⟨Hg1, H1⟩ := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := I.fn .csc w) (e := n + -1 * 1) (r := P.pow (I.fn .csc w) n *
      (I.fn .csc w)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H2)), H2, hp1.1⟩, H2, hp1.1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (I.fn .csc w) n * I.cos k) / I.fn .csc w) (L.fn.cot_csc w) ?_
  refine eq_of_eq_add_mul_sub (P.pow (I.fn .csc w) n * I.sin k) (L.fn.sin_csc w) ?_
  have hx1 : I.fn .csc w ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize I.fn .csc w = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize I.cos w = X3 at *
  generalize I.cos k = X4 at *
  generalize I.sin w = X5 at *
  generalize I.sin k = X6 at *
  generalize I.fn .cot w = X7 at *
  field_simp
  ring

theorem rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.conditions rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.body rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.result rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
  obtain ⟨Hg1, H1⟩ := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := I.fn .csc w) (e := n + -1 * 1) (r := P.pow (I.fn .csc w) n *
      (I.fn .csc w)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H2)), H2, hp1.1⟩, H2, hp1.1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (I.fn .csc w) n * I.sin k) / I.fn .csc w) (L.fn.cot_csc w) ?_
  refine eq_of_eq_add_mul_sub (-(P.pow (I.fn .csc w) n * I.cos k)) (L.fn.sin_csc w) ?_
  have hx1 : I.fn .csc w ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize I.fn .csc w = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize I.sin w = X3 at *
  generalize I.cos k = X4 at *
  generalize I.cos w = X5 at *
  generalize I.sin k = X6 at *
  generalize I.fn .cot w = X7 at *
  field_simp
  ring

theorem rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.conditions rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.body rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.result rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
  obtain ⟨Hg1, H1⟩ := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := I.fn .sec w) (e := n + -1 * 1) (r := P.pow (I.fn .sec w) n *
      (I.fn .sec w)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨(L.fn.tan_of _ (L.fn.sec_ne _ H2)), H2, hp1.1⟩, H2, hp1.1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.fn .sec w) n * I.sin k)) / I.fn .sec w) (L.fn.tan_eq_sin_mul_sec w) ?_
  refine eq_of_eq_add_mul_sub (-(P.pow (I.fn .sec w) n * I.cos k)) (L.fn.cos_eq_inv_sec w) ?_
  have hx1 : I.fn .sec w ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize I.fn .sec w = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize I.cos w = X3 at *
  generalize I.cos k = X4 at *
  generalize I.sin w = X5 at *
  generalize I.sin k = X6 at *
  generalize I.tan w = X7 at *
  field_simp
  ring

theorem rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
