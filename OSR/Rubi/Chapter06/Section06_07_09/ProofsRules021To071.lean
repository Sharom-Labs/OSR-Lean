module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules021To071
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationFunctions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated.conditions rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated.body rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated.result rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  exact ⟨⟨H7, H8, H9⟩, H10, H11⟩

theorem rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated.heads rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated.heads], fun E _ => rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated.heads rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated.heads], fun E _ => rubi06_07_09Rule021LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSinhUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated.conditions rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated.body rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated.result rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  exact ⟨⟨H7, H8, H9⟩, H10, H11⟩

theorem rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated.heads rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated.heads], fun E _ => rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated.heads rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated.heads], fun E _ => rubi06_07_09Rule022LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCoshUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated.conditions rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated.body rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated.result rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  exact ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩

theorem rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated.heads rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated.heads], fun E _ => rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated.heads rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated.heads], fun E _ => rubi06_07_09Rule035LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSinhUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated.conditions rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated.body rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated.result rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  exact ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩

theorem rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated.heads rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated.heads], fun E _ => rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated.heads rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated.heads], fun E _ => rubi06_07_09Rule036LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCoshUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated.conditions rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated.body rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated.result rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "u2" = u2, env "u3" = u3, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated.heads rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated.heads], fun E _ => rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated.heads rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated.heads], fun E _ => rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated.conditions rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated.body rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated.result rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "u2" = u2, env "u3" = u3, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated.heads rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated.heads], fun E _ => rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated.heads rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated.heads], fun E _ => rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting.conditions rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting.body rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting.result rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  simp only [L.fn.sech_eq] at hF ⊢
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.ext.fn "F" [c + d * x]) (e := (k2 : 𝕜)) (r := I.ext.fn "F" [c + d
      * x] ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  have hx1 : I.fn .cosh (c + d * x) ≠ 0 := (L.fn.sech_ne _ H10)
  have hn1 : a * I.fn .cosh (c + d * x) + b ≠ 0 := fun h => H11 (by
    rw [show a + b * (I.fn .cosh (c + d * x))⁻¹ = (a * I.fn .cosh (c + d * x) + b)
        * (1 / I.fn .cosh (c + d
        * x)) by (generalize I.fn .cosh (c + d * x) = X1 at *; field_simp), h, zero_mul])
  have hn2 : b + a * I.fn .cosh (c + d * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, L.cosh_defined _⟩, H8, hp2.1⟩, L.cosh_defined _, hn2⟩, ?_⟩
  generalize I.fn .cosh (c + d * x) = X1 at *
  generalize I.ext.fn "F" [c + d * x] = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize X2 ^ k2 = X4 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting.heads rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting.heads], fun E _ => rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting.heads rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting.heads], fun E _ => rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting.conditions rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting.body rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting.result rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  simp only [L.fn.csch_eq] at hF ⊢
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.ext.fn "F" [c + d * x]) (e := (k2 : 𝕜)) (r := I.ext.fn "F" [c + d
      * x] ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  have hx1 : I.fn .sinh (c + d * x) ≠ 0 := (L.fn.csch_ne _ H10)
  have hn1 : a * I.fn .sinh (c + d * x) + b ≠ 0 := fun h => H11 (by
    rw [show a + b * (I.fn .sinh (c + d * x))⁻¹ = (a * I.fn .sinh (c + d * x) + b)
        * (1 / I.fn .sinh (c + d
        * x)) by (generalize I.fn .sinh (c + d * x) = X1 at *; field_simp), h, zero_mul])
  have hn2 : b + a * I.fn .sinh (c + d * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, L.sinh_defined _⟩, H8, hp2.1⟩, L.sinh_defined _, hn2⟩, ?_⟩
  generalize I.fn .sinh (c + d * x) = X1 at *
  generalize I.ext.fn "F" [c + d * x] = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize X2 ^ k2 = X4 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting.heads rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting.heads], fun E _ => rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting.heads rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting.heads], fun E _ => rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting.conditions rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting.body rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting.result rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  simp only [L.fn.sech_eq] at hF ⊢
  obtain ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.ext.fn "F" [c + d * x]) (e := (k2 : 𝕜)) (r := I.ext.fn "F" [c + d
      * x] ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.ext.fn "G" [c + d * x]) (e := (k3 : 𝕜)) (r := I.ext.fn "G" [c + d
      * x] ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  have hx1 : I.fn .cosh (c + d * x) ≠ 0 := (L.fn.sech_ne _ H13)
  have hn1 : a * I.fn .cosh (c + d * x) + b ≠ 0 := fun h => H14 (by
    rw [show a + b * (I.fn .cosh (c + d * x))⁻¹ = (a * I.fn .cosh (c + d * x) + b)
        * (1 / I.fn .cosh (c + d
        * x)) by (generalize I.fn .cosh (c + d * x) = X1 at *; field_simp), h, zero_mul])
  have hn2 : b + a * I.fn .cosh (c + d * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨⟨hp1.1, L.cosh_defined _⟩, H9, hp2.1⟩, H11, hp3.1⟩, L.cosh_defined _, hn2⟩, ?_⟩
  generalize I.fn .cosh (c + d * x) = X1 at *
  generalize I.ext.fn "F" [c + d * x] = X2 at *
  generalize I.ext.fn "G" [c + d * x] = X3 at *
  generalize (e + f * x) ^ k1 = X4 at *
  generalize X2 ^ k2 = X5 at *
  generalize X3 ^ k3 = X6 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting.heads rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting.heads], fun E _ => rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting.heads rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting.heads], fun E _ => rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting.conditions rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting.body rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting.result rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  simp only [L.fn.csch_eq] at hF ⊢
  obtain ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.ext.fn "F" [c + d * x]) (e := (k2 : 𝕜)) (r := I.ext.fn "F" [c + d
      * x] ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.ext.fn "G" [c + d * x]) (e := (k3 : 𝕜)) (r := I.ext.fn "G" [c + d
      * x] ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  have hx1 : I.fn .sinh (c + d * x) ≠ 0 := (L.fn.csch_ne _ H13)
  have hn1 : a * I.fn .sinh (c + d * x) + b ≠ 0 := fun h => H14 (by
    rw [show a + b * (I.fn .sinh (c + d * x))⁻¹ = (a * I.fn .sinh (c + d * x) + b)
        * (1 / I.fn .sinh (c + d
        * x)) by (generalize I.fn .sinh (c + d * x) = X1 at *; field_simp), h, zero_mul])
  have hn2 : b + a * I.fn .sinh (c + d * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨⟨hp1.1, L.sinh_defined _⟩, H9, hp2.1⟩, H11, hp3.1⟩, L.sinh_defined _, hn2⟩, ?_⟩
  generalize I.fn .sinh (c + d * x) = X1 at *
  generalize I.ext.fn "F" [c + d * x] = X2 at *
  generalize I.ext.fn "G" [c + d * x] = X3 at *
  generalize (e + f * x) ^ k1 = X4 at *
  generalize X2 ^ k2 = X5 at *
  generalize X3 ^ k3 = X6 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting.heads rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting.heads], fun E _ => rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting.heads rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting.heads], fun E _ => rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.conditions rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.body rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.result rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.sinh_add (I.ext.fn "w" [x]) k, L.fn.tanh_eq, L.cosh_add (I.ext.fn "w" [x]) k,
    L.fn.sech_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := I.fn .sinh (I.ext.fn "w" [x])
      * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) n
      * (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, L.cosh_defined _⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, (L.fn.sech_of _ (L.fn.tanh_ne _ H5))⟩,
      ⟨H4, H5⟩, hp1.1⟩, L.cosh_defined _, ?_⟩
  have hx1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.tanh_ne _ H5)
  have hn1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show I.fn .sinh (I.ext.fn "w" [x])
        * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹ = I.fn .sinh (I.ext.fn "w" [x])
        * (1 / I.fn .cosh (I.ext.fn "w" [x])) by (generalize I.fn .sinh (I.ext.fn "w" [x]) = X3 at *; generalize I.fn .cosh (I.ext.fn "w" [x]) = X2 at *; field_simp), h, zero_mul])
  linear_combination (norm := (field_simp; ring))
      (P.pow (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) n
          * I.fn .cosh k / I.fn .sinh (I.ext.fn "w" [x])) * L.fn.hsq (I.ext.fn "w" [x])

theorem rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.conditions rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.body rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.result rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.cosh_add (I.ext.fn "w" [x]) k, L.fn.coth_eq, L.sinh_add (I.ext.fn "w" [x]) k,
    L.fn.csch_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := I.fn .cosh (I.ext.fn "w" [x])
      * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) n
      * (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, L.sinh_defined _⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, (L.fn.csch_of _ (L.fn.coth_ne _ H5))⟩,
      ⟨H4, H5⟩, hp1.1⟩, L.cosh_defined _, ?_⟩
  have hx1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.coth_ne _ H5)
  have hn1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show I.fn .cosh (I.ext.fn "w" [x])
        * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹ = I.fn .cosh (I.ext.fn "w" [x])
        * (1 / I.fn .sinh (I.ext.fn "w" [x])) by (generalize I.fn .cosh (I.ext.fn "w" [x]) = X3 at *; generalize I.fn .sinh (I.ext.fn "w" [x]) = X2 at *; field_simp), h, zero_mul])
  linear_combination (norm := (field_simp; ring))
      (-(P.pow (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) n
          * I.fn .cosh k) / I.fn .cosh (I.ext.fn "w" [x])) * L.fn.hsq (I.ext.fn "w" [x])

theorem rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.conditions rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.body rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.result rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.sinh_add (I.ext.fn "w" [x]) k, L.fn.coth_eq, L.cosh_add (I.ext.fn "w" [x]) k,
    L.fn.csch_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := I.fn .cosh (I.ext.fn "w" [x])
      * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) n
      * (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, L.cosh_defined _⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, (L.fn.csch_of _ (L.fn.coth_ne _ H5))⟩,
      ⟨H4, H5⟩, hp1.1⟩, L.sinh_defined _, ?_⟩
  have hx1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.coth_ne _ H5)
  have hn1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show I.fn .cosh (I.ext.fn "w" [x])
        * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹ = I.fn .cosh (I.ext.fn "w" [x])
        * (1 / I.fn .sinh (I.ext.fn "w" [x])) by (generalize I.fn .cosh (I.ext.fn "w" [x]) = X3 at *; generalize I.fn .sinh (I.ext.fn "w" [x]) = X2 at *; field_simp), h, zero_mul])
  linear_combination (norm := (field_simp; ring))
      (-(P.pow (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) n
          * I.fn .sinh k) / I.fn .cosh (I.ext.fn "w" [x])) * L.fn.hsq (I.ext.fn "w" [x])

theorem rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.conditions rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.body rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.result rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.cosh_add (I.ext.fn "w" [x]) k, L.fn.tanh_eq, L.sinh_add (I.ext.fn "w" [x]) k,
    L.fn.sech_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := I.fn .sinh (I.ext.fn "w" [x])
      * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) n
      * (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, L.sinh_defined _⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, (L.fn.sech_of _ (L.fn.tanh_ne _ H5))⟩,
      ⟨H4, H5⟩, hp1.1⟩, L.sinh_defined _, ?_⟩
  have hx1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.tanh_ne _ H5)
  have hn1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show I.fn .sinh (I.ext.fn "w" [x])
        * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹ = I.fn .sinh (I.ext.fn "w" [x])
        * (1 / I.fn .cosh (I.ext.fn "w" [x])) by (generalize I.fn .sinh (I.ext.fn "w" [x]) = X3 at *; generalize I.fn .cosh (I.ext.fn "w" [x]) = X2 at *; field_simp), h, zero_mul])
  linear_combination (norm := (field_simp; ring))
      (P.pow (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) n
          * I.fn .sinh k / I.fn .sinh (I.ext.fn "w" [x])) * L.fn.hsq (I.ext.fn "w" [x])

theorem rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.conditions rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.body rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.result rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.sinh_add (I.ext.fn "w" [x]) k, L.fn.sech_eq, L.fn.tanh_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .cosh (I.ext.fn "w" [x]))⁻¹ n
      * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, (L.fn.tanh_of _ (L.fn.sech_ne _ H5))⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, H5⟩, hp1.1⟩,
      ⟨L.cosh_defined _, L.sinh_defined _⟩, ?_⟩
  have hx1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.sech_ne _ H5)
  generalize I.ext.fn "w" [x] = X1 at *
  generalize I.fn .cosh X1 = X2 at *
  generalize P.pow X2⁻¹ n = X3 at *
  generalize I.fn .sinh X1 = X4 at *
  generalize I.fn .cosh k = X5 at *
  generalize I.fn .sinh k = X6 at *
  field_simp

theorem rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.conditions rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.body rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.result rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.cosh_add (I.ext.fn "w" [x]) k, L.fn.csch_eq, L.fn.coth_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .sinh (I.ext.fn "w" [x]))⁻¹ n
      * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, (L.fn.coth_of _ (L.fn.csch_ne _ H5))⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, H5⟩, hp1.1⟩,
      ⟨L.cosh_defined _, L.sinh_defined _⟩, ?_⟩
  have hx1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.csch_ne _ H5)
  generalize I.ext.fn "w" [x] = X1 at *
  generalize I.fn .sinh X1 = X2 at *
  generalize P.pow X2⁻¹ n = X3 at *
  generalize I.fn .cosh X1 = X4 at *
  generalize I.fn .cosh k = X5 at *
  generalize I.fn .sinh k = X6 at *
  field_simp

theorem rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.conditions rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.body rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.result rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.sinh_add (I.ext.fn "w" [x]) k, L.fn.csch_eq, L.fn.coth_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .sinh (I.ext.fn "w" [x]))⁻¹ n
      * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, (L.fn.coth_of _ (L.fn.csch_ne _ H5))⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, H5⟩, hp1.1⟩,
      ⟨L.sinh_defined _, L.cosh_defined _⟩, ?_⟩
  have hx1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.csch_ne _ H5)
  generalize I.ext.fn "w" [x] = X1 at *
  generalize I.fn .sinh X1 = X2 at *
  generalize P.pow X2⁻¹ n = X3 at *
  generalize I.fn .cosh k = X4 at *
  generalize I.fn .cosh X1 = X5 at *
  generalize I.fn .sinh k = X6 at *
  field_simp
  ring

theorem rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.conditions rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.body rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.result rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.cosh_add (I.ext.fn "w" [x]) k, L.fn.sech_eq, L.fn.tanh_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .cosh (I.ext.fn "w" [x]))⁻¹ n
      * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, (L.fn.tanh_of _ (L.fn.sech_ne _ H5))⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, H5⟩, hp1.1⟩,
      ⟨L.sinh_defined _, L.cosh_defined _⟩, ?_⟩
  have hx1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.sech_ne _ H5)
  generalize I.ext.fn "w" [x] = X1 at *
  generalize I.fn .cosh X1 = X2 at *
  generalize P.pow X2⁻¹ n = X3 at *
  generalize I.fn .cosh k = X4 at *
  generalize I.fn .sinh X1 = X5 at *
  generalize I.fn .sinh k = X6 at *
  field_simp
  ring

theorem rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
