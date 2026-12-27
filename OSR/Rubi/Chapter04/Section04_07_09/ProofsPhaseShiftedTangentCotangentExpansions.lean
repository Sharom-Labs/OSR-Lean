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
def rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion with
  id := "integration.rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:60"
  conditions := [] }

noncomputable def rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads

theorem rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.conditions rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.body rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.result rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests, rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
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
        (generalize I.sin w = X2 at *; generalize I.cos w = X1 at *; field_simp), h,
          zero_mul])
  generalize I.cos w = X1 at *
  generalize I.sin w = X2 at *
  generalize P.pow (X2 * X1⁻¹) n = X3 at *
  generalize I.cos k = X4 at *
  generalize I.sin k = X5 at *
  field_simp
  ring

theorem rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule062SinOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- The argument `w` is arbitrary; `k` is the constant phase difference. -/
def rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion with
  id := "integration.rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:61"
  conditions := [] }

noncomputable def rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads

theorem rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.conditions rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.body rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.result rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests, rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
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
        (generalize I.cos w = X2 at *; generalize I.sin w = X1 at *; field_simp), h,
          zero_mul])
  generalize I.sin w = X1 at *
  generalize I.cos w = X2 at *
  generalize P.pow (X2 * X1⁻¹) n = X3 at *
  generalize I.cos k = X4 at *
  generalize I.sin k = X5 at *
  field_simp
  ring

theorem rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule063CosOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- The argument `w` is arbitrary; `k` is the constant phase difference. -/
def rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion with
  id := "integration.rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:62"
  conditions := [] }

noncomputable def rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads

theorem rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.conditions rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.body rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.result rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests, rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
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
        (generalize I.cos w = X2 at *; generalize I.sin w = X1 at *; field_simp), h,
          zero_mul])
  generalize I.sin w = X1 at *
  generalize I.cos w = X2 at *
  generalize P.pow (X2 * X1⁻¹) n = X3 at *
  generalize I.cos k = X4 at *
  generalize I.sin k = X5 at *
  field_simp
  ring

theorem rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule064SinOfLinearInFunctionTimesPowerOfCotOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- The argument `w` is arbitrary; `k` is the constant phase difference. -/
def rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion with
  id := "integration.rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:63"
  conditions := [] }

noncomputable def rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads

theorem rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.conditions rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.body rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.result rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests, rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  have hdw : I.ext.fnDefined "w" [x] := by tauto
  simp only [hdw, true_and, and_true] at hF ⊢
  generalize I.ext.fn "w" [x] = w at *
  simp only [L.fn.sin_add, L.fn.cos_add, sub_eq_add_neg] at hF ⊢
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
        (generalize I.sin w = X2 at *; generalize I.cos w = X1 at *; field_simp), h,
          zero_mul])
  generalize I.cos w = X1 at *
  generalize I.sin w = X2 at *
  generalize P.pow (X2 * X1⁻¹) n = X3 at *
  generalize I.cos k = X4 at *
  generalize I.sin k = X5 at *
  field_simp
  ring

theorem rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.heads rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests.heads, rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansion.heads], fun E _ => rubi04_07_09Rule065CosOfLinearInFunctionTimesPowerOfTanOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
