module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules023To069
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Shifted-phase trigonometric expansions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The argument `w` is arbitrary; `k` is the constant phase difference. -/
def rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion with
  id := "integration.rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:64"
  conditions := [] }

noncomputable def rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads

theorem rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.conditions rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.body rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.result rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests, rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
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

theorem rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule066SinOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- The argument `w` is arbitrary; `k` is the constant phase difference. -/
def rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion with
  id := "integration.rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:65"
  conditions := [] }

noncomputable def rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads

theorem rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.conditions rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.body rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.result rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests, rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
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

theorem rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule067CosOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- The argument `w` is arbitrary; `k` is the constant phase difference. -/
def rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion with
  id := "integration.rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:66"
  conditions := [] }

noncomputable def rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads

theorem rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.conditions rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.body rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.result rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests, rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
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

theorem rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule068SinOfLinearInFunctionTimesPowerOfCscOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- The argument `w` is arbitrary; `k` is the constant phase difference. -/
def rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion with
  id := "integration.rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:67"
  conditions := [] }

noncomputable def rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads

theorem rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.conditions rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.body rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.result rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests, rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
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

theorem rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule069CosOfLinearInFunctionTimesPowerOfSecOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
