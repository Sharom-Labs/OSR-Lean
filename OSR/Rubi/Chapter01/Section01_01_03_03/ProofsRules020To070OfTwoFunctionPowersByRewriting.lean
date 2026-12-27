module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules020To070
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_03Rule020TwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule020TwoBinomialPowersRewriting.conditions rubi01_01_03_03Rule020TwoBinomialPowersRewriting.body rubi01_01_03_03Rule020TwoBinomialPowersRewriting.result rubi01_01_03_03Rule020TwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule020TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d,
      env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, -, -, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  simp only [hp1.2] at H7 H9 ⊢
  have hn1 : x ^ k1 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k1) (e := (k2 : 𝕜)) (r := (x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * x ^ k1 = (x ^ k1 * b + a) by ring, ])
  have hn2 : x ^ k1 * d + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := c + d * x ^ k1) (e := (k3 : 𝕜)) (r := (x ^ k1
      * d + c) ^ k3) k3 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show c + d * x ^ k1 = (x ^ k1 * d + c) by ring, ])
  have hz1 : (x ^ k1 * d + c) ^ (-k3) = ((x ^ k1
      * d + c) ^ k3)⁻¹ := zpow_eq_of_exponent_shift (n := k3) hn2 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c + d * x ^ k1) (e := -1 * (k3 : 𝕜)) (r := ((x ^ k1
      * d + c) ^ k3)⁻¹) (-k3) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show c + d * x ^ k1 = (x ^ k1 * d + c) by ring, hz1])
  simp only [hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨hp1.1, hp4.1⟩, inv_ne_zero ((zpow_ne_zero k3 hn2))⟩, ?_⟩
  have hx1 : (x ^ k1 * d + c) ^ k3 ≠ 0 := (zpow_ne_zero k3 hn2)
  generalize x ^ k1 = X1 at *
  generalize (X1 * b + a) ^ k2 = X2 at *
  generalize (X1 * d + c) ^ k3 = X3 at *
  field_simp

theorem rubi01_01_03_03Rule020TwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule020TwoBinomialPowersRewriting.heads rubi01_01_03_03Rule020TwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule020TwoBinomialPowersRewriting.heads], fun E _ => rubi01_01_03_03Rule020TwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_03Rule020TwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule020TwoBinomialPowersRewriting.heads rubi01_01_03_03Rule020TwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule020TwoBinomialPowersRewriting.heads], fun E _ => rubi01_01_03_03Rule020TwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated.conditions rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated.body rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated.result rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "q" = q at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5, H6⟩ := hF
  exact ⟨⟨H3, H4⟩, H5, H6⟩

theorem rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated.heads rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated.heads], fun E _ => rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated.heads rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated.heads], fun E _ => rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting.conditions rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting.body rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting.result rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, ⟨H1, k2, hi1⟩, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) * (k2 : 𝕜) := by rw [← hi1]; field_simp
  obtain ⟨⟨H5, H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) * (k2 : 𝕜)
      * (k1 : 𝕜)⁻¹) (r := x ^ k2) k2 ((L.pow.ne_zero _ _ H5))
      hi1 rfl
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) * (k2 : 𝕜)) (r := x ^ (k1 * k2)) (k1
      * k2) (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.ext.fn "u" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "u" [x] ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  have hz1 : (x ^ k2) ^ k1 = x ^ (k1 * k2) := by
    rw [← zpow_mul, show k2 * k1 = k1 * k2 by ring]
  have hp4 := L.pow_eq_of_zpow_eq (v := x ^ k2 * I.ext.fn "u" [x]) (e := (k1 : 𝕜)) (r := x ^ (k1 * k2)
      * I.ext.fn "u" [x] ^ k1) k1 (mul_ne_zero ((zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))) ((L.pow.ne_zero _ _ H7)))
      (by ring) (by
      rw [show x ^ k2 * I.ext.fn "u" [x] = x ^ k2 * I.ext.fn "u" [x] by ring, mul_zpow, hz1])
  simp only [hp4.2, and_true]
  exact ⟨⟨⟨⟨H3, hp1.1⟩, H6⟩, hp4.1⟩, H8, H9⟩

theorem rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting.heads rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting.heads], fun E _ => rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting.heads rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting.heads], fun E _ => rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
