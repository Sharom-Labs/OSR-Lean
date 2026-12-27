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

theorem rubi04_07_02Rule007FunctionTimesLinearInCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule007FunctionTimesLinearInCotRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_02Rule007FunctionTimesLinearInCotRewriting.body)
      rubi04_07_02Rule007FunctionTimesLinearInCotRewriting.result rubi04_07_02Rule007FunctionTimesLinearInCotRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_02Rule007FunctionTimesLinearInCotRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_02Rule007FunctionTimesLinearInCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hdu : I.ext.fnDefined "u" [x] := hF.2.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨(L.fn.tan_of _ H4), (L.fn.tan_of _ H4), mul_ne_zero ((L.fn.cot_ne _ H5)) (inv_ne_zero
      (H4))⟩, ?_⟩
  have hx1 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H5)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_02Rule007FunctionTimesLinearInCotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule007FunctionTimesLinearInCotRewriting.heads rubi04_07_02Rule007FunctionTimesLinearInCotRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_02Rule007FunctionTimesLinearInCotRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_02Rule007FunctionTimesLinearInCotRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_02Rule007FunctionTimesLinearInCotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule007FunctionTimesLinearInCotRewriting.heads rubi04_07_02Rule007FunctionTimesLinearInCotRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_02Rule007FunctionTimesLinearInCotRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_02Rule007FunctionTimesLinearInCotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_02Rule008FunctionTimesLinearInTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule008FunctionTimesLinearInTanRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_02Rule008FunctionTimesLinearInTanRewriting.body)
      rubi04_07_02Rule008FunctionTimesLinearInTanRewriting.result rubi04_07_02Rule008FunctionTimesLinearInTanRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_02Rule008FunctionTimesLinearInTanRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_02Rule008FunctionTimesLinearInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hdu : I.ext.fnDefined "u" [x] := hF.2.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨(L.fn.cot_of _ H4), (L.fn.cot_of _ H4), mul_ne_zero ((L.fn.tan_ne _ H5)) (inv_ne_zero
      (H4))⟩, ?_⟩
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H5)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_02Rule008FunctionTimesLinearInTanRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule008FunctionTimesLinearInTanRewriting.heads rubi04_07_02Rule008FunctionTimesLinearInTanRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_02Rule008FunctionTimesLinearInTanRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_02Rule008FunctionTimesLinearInTanRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_02Rule008FunctionTimesLinearInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule008FunctionTimesLinearInTanRewriting.heads rubi04_07_02Rule008FunctionTimesLinearInTanRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_02Rule008FunctionTimesLinearInTanRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_02Rule008FunctionTimesLinearInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting.conditions rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting.body rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting.result rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := c * I.tan (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.tan
      (a + b * x)) n * ((c * I.tan (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6, H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.tan (a + b * x)) n * u * (B * I.tan
      (a + b * x) + C * I.fn .cot (a + b * x) * I.tan (a + b * x) + C))) / I.tan (a + b * x))
      (L.fn.cot_eq_inv_tan (a + b * x)) ?_
  have hn1 : I.tan (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination c * h)
  generalize I.tan (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .cot (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting.heads rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting.heads], fun E _ => rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting.heads rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting.heads], fun E _ => rubi04_07_02Rule009FunctionTimesTanPowerTimesQuadraticInCotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting.conditions rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting.body rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting.result rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B,
      env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) (e := n + -1 * 2)
      (r := P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) n * ((c * (I.cos (a + b * x) *
      (I.sin (a + b * x))⁻¹)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6, H6⟩, ?_⟩
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H8)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H6)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) n = X3 at *
  field_simp
  ring

theorem rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting.heads rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting.heads], fun E _ => rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting.heads rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting.heads], fun E _ => rubi04_07_02Rule010FunctionTimesCotPowerTimesQuadraticInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
