module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules030To033
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting.conditions rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting.body rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting.result rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1⟩ := hc
  obtain ⟨⟨H2, H3, H4⟩, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.fn .arccosh (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arccosh (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H5, hp1.1⟩, H2, H3, H4⟩, ?_⟩
  ring

theorem rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting.heads rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting.heads rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated.conditions rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated.body rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated.result rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, H7, H8⟩ := hF
  exact ⟨⟨H4, H5, H6⟩, H7, H8⟩

theorem rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated.heads rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated.heads rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting.conditions rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting.body rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting.result rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d1" = d1, env "e1" = e1, env "p" = p, env "d2" = d2, env "e2" = e2, env "c" = c,
      env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, hq2, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨⟨H7, H8, H9⟩, H10⟩, H11⟩, H12, H13⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H10 (by push_cast; ring)
  have hn1 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination d1 * h)
  have hb1 : (d1 + (c * d1) * x) ^ k2 = d1 ^ k2 * (c * x + 1) ^ k2 := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d1 + (c
      * d1) * x) 2 * (d1 ^ k2 * (c * x + 1) ^ k2)) k2 H10
      (by ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ (k2 + 1) H11 (by push_cast; ring)
  have hn2 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination -d2 * h)
  have hb2 : (d2 + (-(c * d2)) * x) ^ k2 = (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2 := by
    rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d2 + (-(c * d2))
      * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d2 + (-(c * d2)) * x) 2 * ((-1 : 𝕜) ^ k2
      * d2 ^ k2 * (c * x - 1) ^ k2)) k2 H11
      (by ring) (by rw [hb2])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.fn .arccosh (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arccosh (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H12, hp3.1⟩, H7, H8, H9⟩, ?_⟩
  ring

theorem rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting.heads rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting.heads rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting.conditions rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting.body rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting.result rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d1" = d1, env "e1" = e1, env "p" = p, env "d2" = d2, env "e2" = e2, env "a" = a,
      env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, hq2, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨⟨H9, H10, H11⟩, H12⟩, H13⟩, H14, H15⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H12 (by push_cast; ring)
  have hn1 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination d1 * h)
  have hb1 : (d1 + (c * d1) * x) ^ k2 = d1 ^ k2 * (c * x + 1) ^ k2 := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d1 + (c
      * d1) * x) 2 * (d1 ^ k2 * (c * x + 1) ^ k2)) k2 H12
      (by ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ (k2 + 1) H13 (by push_cast; ring)
  have hn2 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination -d2 * h)
  have hb2 : (d2 + (-(c * d2)) * x) ^ k2 = (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2 := by
    rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d2 + (-(c * d2))
      * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d2 + (-(c * d2)) * x) 2 * ((-1 : 𝕜) ^ k2
      * d2 ^ k2 * (c * x - 1) ^ k2)) k2 H13
      (by ring) (by rw [hb2])
  have hn3 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨H9, H10, H11⟩, H14, hp3.1⟩, ?_⟩
  ring

theorem rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting.heads rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting.heads rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
