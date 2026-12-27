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

theorem rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.conditions rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.body rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.result rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.sin (a + b * x)) (e := n + -1 * 1) (r := P.pow (c * I.sin
      (a + b * x)) n * (c * I.sin (a + b * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨hp1.1, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.sin (a + b * x)) n * B * I.fn .csc
      (a + b * x) * u)) / I.sin (a + b * x)) (L.fn.sin_csc (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H7)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ H7)
  generalize I.sin (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .csc (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.heads rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.heads], fun E _ => rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.heads rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.heads], fun E _ => rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.conditions rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.body rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.result rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.cos (a + b * x)) (e := n + -1 * 1) (r := P.pow (c * I.cos
      (a + b * x)) n * (c * I.cos (a + b * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨hp1.1, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.cos (a + b * x)) n * B * I.fn .sec
      (a + b * x) * u)) / I.cos (a + b * x)) (L.fn.cos_eq_inv_sec (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ H7)
  have hx2 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H7)
  generalize I.cos (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .sec (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.heads rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.heads], fun E _ => rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.heads rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.heads], fun E _ => rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule013FunctionTimesLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.conditions rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.body rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.result rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule013FunctionTimesLinearInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule013FunctionTimesLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨(L.fn.csc_ne _ hF), ?_⟩
  refine eq_of_eq_add_mul_sub ((-(B * I.fn .csc (a + b * x) * u)) / I.sin (a + b * x)) (L.fn.sin_csc
      (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero hF)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ hF)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_01Rule013FunctionTimesLinearInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.heads rubi04_07_01Rule013FunctionTimesLinearInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.heads], fun E _ => rubi04_07_01Rule013FunctionTimesLinearInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule013FunctionTimesLinearInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.heads rubi04_07_01Rule013FunctionTimesLinearInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.heads], fun E _ => rubi04_07_01Rule013FunctionTimesLinearInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule014FunctionTimesLinearInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.conditions rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.body rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.result rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule014FunctionTimesLinearInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule014FunctionTimesLinearInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨(L.fn.sec_ne _ hF), ?_⟩
  refine eq_of_eq_add_mul_sub ((-(B * I.fn .sec (a + b * x) * u)) / I.cos (a + b * x)) (L.fn.cos_eq_inv_sec
      (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ hF)
  have hx2 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero hF)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_01Rule014FunctionTimesLinearInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.heads rubi04_07_01Rule014FunctionTimesLinearInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.heads], fun E _ => rubi04_07_01Rule014FunctionTimesLinearInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule014FunctionTimesLinearInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.heads rubi04_07_01Rule014FunctionTimesLinearInSecRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.heads], fun E _ => rubi04_07_01Rule014FunctionTimesLinearInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.conditions rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.body rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.result rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B,
      env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := c * I.sin (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.sin
      (a + b * x)) n * ((c * I.sin (a + b * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨hp1.1, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.sin (a + b * x)) n * I.fn .csc (a + b * x) * u *
      (B * I.sin (a + b * x) + C * I.fn .csc (a + b * x) * I.sin (a + b * x) + C))) / I.sin
      (a + b * x) ^ 2) (L.fn.sin_csc (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H7)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ H7)
  generalize I.sin (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .csc (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.heads rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.heads], fun E _ => rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.heads rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.heads], fun E _ => rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.conditions rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.body rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.result rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B,
      env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := c * I.cos (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.cos
      (a + b * x)) n * ((c * I.cos (a + b * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨hp1.1, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.cos (a + b * x)) n * I.fn .sec (a + b * x) * u *
      (B * I.cos (a + b * x) + C * I.cos (a + b * x) * I.fn .sec (a + b * x) + C))) / I.cos
      (a + b * x) ^ 2) (L.fn.cos_eq_inv_sec (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ H7)
  have hx2 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H7)
  generalize I.cos (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .sec (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.heads rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.heads], fun E _ => rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.heads rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.heads], fun E _ => rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
