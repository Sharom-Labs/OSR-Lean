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

theorem rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.conditions rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.body rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.result rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .sec (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.fn .sec
      (a + b * x)) n * ((c * I.fn .sec (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6, H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.fn .sec (a + b * x)) n * u * (B * I.fn .sec
      (a + b * x) + C * I.cos (a + b * x) * I.fn .sec (a + b * x) + C))) / I.fn .sec (a + b * x))
      (L.fn.cos_eq_inv_sec (a + b * x)) ?_
  have hx1 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.cos (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.heads rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.heads], fun E _ => rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.heads rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.heads], fun E _ => rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.conditions rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.body rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.result rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .csc (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.fn .csc
      (a + b * x)) n * ((c * I.fn .csc (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6, H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.fn .csc (a + b * x)) n * u * (B * I.fn .csc
      (a + b * x) + C * I.fn .csc (a + b * x) * I.sin (a + b * x) + C))) / I.fn .csc (a + b * x))
      (L.fn.sin_csc (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.sin (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.heads rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.heads], fun E _ => rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.heads rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.heads], fun E _ => rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.conditions rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.body rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.result rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .sec (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.fn .sec
      (a + b * x)) n * ((c * I.fn .sec (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.fn .sec (a + b * x)) n * C * u * (I.cos
      (a + b * x) * I.fn .sec (a + b * x) + 1))) / I.fn .sec (a + b * x)) (L.fn.cos_eq_inv_sec
      (a + b * x)) ?_
  have hx1 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.cos (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.heads rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.heads], fun E _ => rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.heads rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.heads], fun E _ => rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.conditions rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.body rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.result rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .csc (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.fn .csc
      (a + b * x)) n * ((c * I.fn .csc (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.fn .csc (a + b * x)) n * C * u * (I.fn .csc
      (a + b * x) * I.sin (a + b * x) + 1))) / I.fn .csc (a + b * x)) (L.fn.sin_csc (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.sin (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.heads rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.heads], fun E _ => rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.heads rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.heads], fun E _ => rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_03Rule013FunctionTimesLinearInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.body)
      rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.result rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule013FunctionTimesLinearInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule013FunctionTimesLinearInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨(L.fn.sec_of _ hF), (L.fn.sec_of _ hF), inv_ne_zero (hF)⟩, ?_⟩
  generalize I.cos (a + b * x) = X1 at *
  field_simp
  ring

theorem rubi04_07_03Rule013FunctionTimesLinearInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.heads rubi04_07_03Rule013FunctionTimesLinearInCosRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule013FunctionTimesLinearInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule013FunctionTimesLinearInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.heads rubi04_07_03Rule013FunctionTimesLinearInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule013FunctionTimesLinearInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule014FunctionTimesLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.body)
      rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.result rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule014FunctionTimesLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule014FunctionTimesLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨(L.fn.csc_of _ hF), (L.fn.csc_of _ hF), inv_ne_zero (hF)⟩, ?_⟩
  generalize I.sin (a + b * x) = X1 at *
  field_simp
  ring

theorem rubi04_07_03Rule014FunctionTimesLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.heads rubi04_07_03Rule014FunctionTimesLinearInSinRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule014FunctionTimesLinearInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule014FunctionTimesLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.heads rubi04_07_03Rule014FunctionTimesLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule014FunctionTimesLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

end OSR.Rubi
