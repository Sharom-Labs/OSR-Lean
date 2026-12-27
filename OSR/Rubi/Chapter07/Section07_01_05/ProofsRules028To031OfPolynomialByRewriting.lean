module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules028To031
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting.conditions rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting.body rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting.result rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1⟩ := hc
  obtain ⟨⟨H2, H3, H4⟩, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.fn .arcsinh (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arcsinh (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H5, hp1.1⟩, H2, H3, H4⟩, ?_⟩
  ring

theorem rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting.heads rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting.heads rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated.conditions rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated.body rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated.result rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, H7, H8⟩ := hF
  exact ⟨⟨H4, H5, H6⟩, H7, H8⟩

theorem rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated.heads rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated.heads rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting.conditions rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting.body rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting.result rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, rfl, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨⟨⟨H5, H6, H7⟩, H8⟩, H9, H10⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination d * h)
  have hb1 : (d + c ^ 2 * d * x ^ 2) ^ k2 = d ^ k2 * (c ^ 2 * x ^ 2 + 1) ^ k2 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + c ^ 2 * d
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + c ^ 2 * d * x ^ 2) 2 * (d ^ k2 * (c ^ 2
      * x ^ 2 + 1) ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .arcsinh (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arcsinh (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, H9, hp2.1⟩, H5, H6, H7⟩, ?_⟩
  ring

theorem rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting.heads rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting.heads rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting.conditions rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting.body rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting.result rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, rfl, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨⟨⟨H7, H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H10 (by push_cast; ring)
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination d * h)
  have hb1 : (d + c ^ 2 * d * x ^ 2) ^ k2 = d ^ k2 * (c ^ 2 * x ^ 2 + 1) ^ k2 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + c ^ 2 * d
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + c ^ 2 * d * x ^ 2) 2 * (d ^ k2 * (c ^ 2
      * x ^ 2 + 1) ^ k2)) k2 H10
      (by ring) (by rw [hb1])
  have hn2 : a + I.fn .arcsinh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arcsinh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, ⟨H7, H8, H9⟩, H11, hp2.1⟩, ?_⟩
  ring

theorem rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting.heads rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting.heads rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
