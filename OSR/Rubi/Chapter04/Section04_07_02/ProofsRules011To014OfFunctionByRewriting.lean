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

theorem rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting.conditions rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting.body rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting.result rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := c * I.tan (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.tan
      (a + b * x)) n * ((c * I.tan (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.tan (a + b * x)) n * C * u * (I.fn .cot
      (a + b * x) * I.tan (a + b * x) + 1))) / I.tan (a + b * x)) (L.fn.cot_eq_inv_tan (a + b * x)) ?_
  have hn1 : I.tan (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination c * h)
  generalize I.tan (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .cot (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting.heads rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting.heads], fun E _ => rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting.heads rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting.heads], fun E _ => rubi04_07_02Rule011FunctionTimesTanPowerTimesQuadraticBinomialInCotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting.conditions rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting.body rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting.result rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) (e := n + -1 * 2)
      (r := P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) n * ((c * (I.cos (a + b * x) *
      (I.sin (a + b * x))⁻¹)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H8)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H6)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) n = X3 at *
  field_simp
  ring

theorem rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting.heads rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting.heads], fun E _ => rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting.heads rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting.heads], fun E _ => rubi04_07_02Rule012FunctionTimesCotPowerTimesQuadraticBinomialInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting.body)
      rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting.result rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hdu : I.ext.fnDefined "u" [x] := hF.2.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  refine ⟨⟨⟨(L.fn.tan_of _ H4), (L.fn.tan_of _ H4)⟩, (L.fn.tan_of _ H4), pow_ne_zero _ (mul_ne_zero
      ((L.fn.cot_ne _ H5)) (inv_ne_zero (H4)))⟩, ?_⟩
  have hx1 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H5)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting.heads rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting.heads rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rubi04_07_02Rule013FunctionTimesQuadraticInCotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting.body)
      rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting.result rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hdu : I.ext.fnDefined "u" [x] := hF.2.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  refine ⟨⟨⟨(L.fn.cot_of _ H4), (L.fn.cot_of _ H4)⟩, (L.fn.cot_of _ H4), pow_ne_zero _ (mul_ne_zero
      ((L.fn.tan_ne _ H5)) (inv_ne_zero (H4)))⟩, ?_⟩
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H5)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting.heads rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting.heads rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rubi04_07_02Rule014FunctionTimesQuadraticInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

end OSR.Rubi
