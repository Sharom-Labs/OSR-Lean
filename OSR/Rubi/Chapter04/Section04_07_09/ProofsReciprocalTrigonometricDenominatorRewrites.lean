module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules023To069
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Clear reciprocal trigonometric functions from affine denominators -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions : CalculusRule := { rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting with
  id := "integration.rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:35"
  conditions := [] }

noncomputable def rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.heads : List HeadSemantics := rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting.heads

theorem rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.conditions rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.body rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.result rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions, rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : b + a * I.cos (c + d * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.cos
      (c + d * x) = 0 => (L.fn.add_mul_cos_ne_zero_of_sec (a := a) (b := b) (u := c + d * x)
      (L.fn.sec_ne _ H9) H10) (by linear_combination h)) (by linear_combination h)
  refine ⟨⟨⟨H7, H8⟩, hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow F n * P.pow (e + f * x) m * b * I.fn .sec (c + d * x)) /
      ((a + b * I.fn .sec (c + d * x)) * (a * I.cos (c + d * x) + b))) (L.fn.cos_eq_inv_sec (c + d * x)) ?_
  have hx1 : I.fn .sec (c + d * x) ≠ 0 := (L.fn.sec_ne_zero H9)
  rw [show a * I.cos (c + d * x) + b = b + a * I.cos (c + d * x) by ring]
  generalize P.pow (e + f * x) m = X1 at *
  generalize P.pow F n = X2 at *
  generalize I.fn .sec (c + d * x) = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : b + a * X4 = D1 at *
  generalize eD2 : a + b * X3 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.heads rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.heads, rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting.heads], fun E _ => rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.heads rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.heads, rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewriting.heads], fun E _ => rubi04_07_09Rule035LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions : CalculusRule := { rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting with
  id := "integration.rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:36"
  conditions := [] }

noncomputable def rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.heads : List HeadSemantics := rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting.heads

theorem rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.conditions rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.body rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.result rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions, rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : b + a * I.sin (c + d * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.sin
      (c + d * x) = 0 => (L.fn.add_mul_sin_ne_zero_of_csc (a := a) (b := b) (u := c + d * x)
      (L.fn.csc_ne _ H9) H10) (by linear_combination h)) (by linear_combination h)
  refine ⟨⟨⟨H7, H8⟩, hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow F n * P.pow (e + f * x) m * b * I.fn .csc (c + d * x)) /
      ((a + b * I.fn .csc (c + d * x)) * (a * I.sin (c + d * x) + b))) (L.fn.sin_csc (c + d * x)) ?_
  have hx1 : I.fn .csc (c + d * x) ≠ 0 := (L.fn.csc_ne_zero H9)
  rw [show a * I.sin (c + d * x) + b = b + a * I.sin (c + d * x) by ring]
  generalize P.pow (e + f * x) m = X1 at *
  generalize P.pow F n = X2 at *
  generalize I.fn .csc (c + d * x) = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize eD1 : b + a * X4 = D1 at *
  generalize eD2 : a + b * X3 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.heads rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.heads, rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting.heads], fun E _ => rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.heads rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.heads, rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewriting.heads], fun E _ => rubi04_07_09Rule036LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions : CalculusRule := { rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting with
  id := "integration.rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:37"
  conditions := [] }

noncomputable def rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.heads : List HeadSemantics := rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting.heads

theorem rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.conditions rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.body rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.result rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions, rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hn1 : b + a * I.cos (c + d * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.cos
      (c + d * x) = 0 => (L.fn.add_mul_cos_ne_zero_of_sec (a := a) (b := b) (u := c + d * x)
      (L.fn.sec_ne _ H11) H12) (by linear_combination h)) (by linear_combination h)
  refine ⟨⟨⟨⟨H8, H9⟩, H10⟩, hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow F n * P.pow G p * P.pow (e + f * x) m * b * I.fn .sec (c + d * x)) /
      ((a + b * I.fn .sec (c + d * x)) * (a * I.cos (c + d * x) + b))) (L.fn.cos_eq_inv_sec (c + d * x)) ?_
  have hx1 : I.fn .sec (c + d * x) ≠ 0 := (L.fn.sec_ne_zero H11)
  rw [show a * I.cos (c + d * x) + b = b + a * I.cos (c + d * x) by ring]
  generalize P.pow (e + f * x) m = X1 at *
  generalize P.pow F n = X2 at *
  generalize P.pow G p = X3 at *
  generalize I.fn .sec (c + d * x) = X4 at *
  generalize I.cos (c + d * x) = X5 at *
  generalize eD1 : b + a * X5 = D1 at *
  generalize eD2 : a + b * X4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.heads rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.heads, rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting.heads], fun E _ => rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.heads rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions.heads, rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewriting.heads], fun E _ => rubi04_07_09Rule037LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSecRewritingDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions : CalculusRule := { rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting with
  id := "integration.rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:38"
  conditions := [] }

noncomputable def rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.heads : List HeadSemantics := rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting.heads

theorem rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.conditions rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.body rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.result rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions, rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hn1 : b + a * I.sin (c + d * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.sin
      (c + d * x) = 0 => (L.fn.add_mul_sin_ne_zero_of_csc (a := a) (b := b) (u := c + d * x)
      (L.fn.csc_ne _ H11) H12) (by linear_combination h)) (by linear_combination h)
  refine ⟨⟨⟨⟨H8, H9⟩, H10⟩, hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow F n * P.pow G p * P.pow (e + f * x) m * b * I.fn .csc (c + d * x)) /
      ((a + b * I.fn .csc (c + d * x)) * (a * I.sin (c + d * x) + b))) (L.fn.sin_csc (c + d * x)) ?_
  have hx1 : I.fn .csc (c + d * x) ≠ 0 := (L.fn.csc_ne_zero H11)
  rw [show a * I.sin (c + d * x) + b = b + a * I.sin (c + d * x) by ring]
  generalize P.pow (e + f * x) m = X1 at *
  generalize P.pow F n = X2 at *
  generalize P.pow G p = X3 at *
  generalize I.fn .csc (c + d * x) = X4 at *
  generalize I.sin (c + d * x) = X5 at *
  generalize eD1 : b + a * X5 = D1 at *
  generalize eD2 : a + b * X4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.heads rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.heads, rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting.heads], fun E _ => rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.heads rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions.heads, rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewriting.heads], fun E _ => rubi04_07_09Rule038LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCscRewritingDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
