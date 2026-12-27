module

public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule001LinearPowerTimesSinPowerOverLinearInSinExpansion
public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule002LinearPowerTimesCosPowerOverLinearInCosExpansion
public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule011LinearPowerTimesCosPowerOverLinearInSinExpansion
public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule012LinearPowerTimesSinPowerOverLinearInCosExpansion
public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansion
public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansion
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Expand sine and cosine powers by integer shifts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions : CalculusRule := { rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy with
  id := "integration.rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:1"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions.conditions rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions.body
        rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions.result rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions, rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp3 := L.shift (v := I.sin (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.sin (c + d * x)) n * (I.sin (c + d * x))⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [hp3.2, and_true]
  refine ⟨⟨⟨H5, hp3.1⟩, ⟨H5, hp3.1⟩, H7⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.sin (c + d * x) = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_real : rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions.HoldsForAllExponents .real :=
    rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_complex : rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions.HoldsForAllExponents .complex :=
    rubi04_07_09Rule001LinearPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions : CalculusRule := { rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy with
  id := "integration.rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:2"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions.conditions rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions.body
        rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions.result rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions, rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp3 := L.shift (v := I.cos (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.cos (c + d * x)) n * (I.cos (c + d * x))⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [hp3.2, and_true]
  refine ⟨⟨⟨H5, hp3.1⟩, ⟨H5, hp3.1⟩, H7⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.cos (c + d * x) = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_real : rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions.HoldsForAllExponents .real :=
    rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_complex : rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions.HoldsForAllExponents .complex :=
    rubi04_07_09Rule002LinearPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyDenominatorConditions : CalculusRule := { rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy with
  id := "integration.rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:11"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyDenominatorConditions.conditions rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyDenominatorConditions.body
        rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyDenominatorConditions.result rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyDenominatorConditions, rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  have H5 := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp3 := L.shift (v := I.cos (c + d * x)) (e := n + -1 * 2) (r := P.pow (I.cos (c + d * x)) n * (I.cos (c + d * x) ^ 2)⁻¹) 1 (-2) H7 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [hp3.2, and_true]
  refine ⟨⟨⟨H6, hp3.1⟩, ⟨H6, hp3.1⟩, ⟨H6, hp3.1⟩, H8⟩, ⟨⟨pow_ne_zero _ (H5), H5⟩,
      pow_ne_zero _ (H5)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.cos (c + d * x)) n * P.pow (e + f * x) m)) / (I.cos (c + d * x) ^ 2 *
      (a + b * I.sin (c + d * x)))) (L.fn.cos_sq_eq (c + d * x)) ?_
  have hx1 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.cos (c + d * x) = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize eD1 : a + b * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_real : rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyDenominatorConditions.HoldsForAllExponents .real :=
    rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_complex : rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyDenominatorConditions.HoldsForAllExponents .complex :=
    rubi04_07_09Rule011LinearPowerTimesCosPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyDenominatorConditions : CalculusRule := { rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy with
  id := "integration.rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:12"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyDenominatorConditions.conditions rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyDenominatorConditions.body
        rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyDenominatorConditions.result rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyDenominatorConditions, rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  have H5 := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp3 := L.shift (v := I.sin (c + d * x)) (e := n + -1 * 2) (r := P.pow (I.sin (c + d * x)) n * (I.sin (c + d * x) ^ 2)⁻¹) 1 (-2) H7 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [hp3.2, and_true]
  refine ⟨⟨⟨H6, hp3.1⟩, ⟨H6, hp3.1⟩, ⟨H6, hp3.1⟩, H8⟩, ⟨⟨pow_ne_zero _ (H5), H5⟩,
      pow_ne_zero _ (H5)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (e + f * x) m * P.pow (I.sin (c + d * x)) n)) / (I.sin (c + d * x) ^ 2 *
      (a + b * I.cos (c + d * x)))) (L.fn.cos_sq_eq (c + d * x)) ?_
  have hx1 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.sin (c + d * x) = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : a + b * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_real : rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyDenominatorConditions.HoldsForAllExponents .real :=
    rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_complex : rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyDenominatorConditions.HoldsForAllExponents .complex :=
    rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions : CalculusRule := { rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy with
  id := "integration.rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:25"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions.conditions rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions.body
        rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions.result rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions, rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p,
      env "n" = n, env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp4 := L.shift (v := I.sin (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.sin (c + d * x)) n * (I.sin (c + d * x))⁻¹) 1 (-1) H7 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [hp4.2, and_true]
  refine ⟨⟨⟨⟨H5, H6⟩, hp4.1⟩, ⟨⟨H5, H6⟩, hp4.1⟩, H8⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X1 p = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_real : rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions.HoldsForAllExponents .real :=
    rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_complex : rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions.HoldsForAllExponents .complex :=
    rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions : CalculusRule := { rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy with
  id := "integration.rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:26"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions.conditions rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions.body
        rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions.result rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions, rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p,
      env "n" = n, env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp4 := L.shift (v := I.cos (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.cos (c + d * x)) n * (I.cos (c + d * x))⁻¹) 1 (-1) H7 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [hp4.2, and_true]
  refine ⟨⟨⟨⟨H5, H6⟩, hp4.1⟩, ⟨⟨H5, H6⟩, hp4.1⟩, H8⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X1 p = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_real : rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions.HoldsForAllExponents .real :=
    rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_complex : rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions.HoldsForAllExponents .complex :=
    rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
