module

public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules007To022AndVersion4_16Rule003
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.conditions rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.body rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.result rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, ⟨⟨H4, H5⟩, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := (a + b)
      * I.ext.fn "v" [x] + I.ext.fn "w" [x]) (e := I.ext.fn "p" [x]) (r := P.pow (a
      * I.ext.fn "v" [x] + b
      * I.ext.fn "v" [x] + I.ext.fn "w" [x]) (I.ext.fn "p" [x])) 1 0 H8 (by ring)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H3, ⟨H5, H6⟩, H7, hp1.1⟩

theorem rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.heads rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.heads], fun E _ => rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.heads rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.heads], fun E _ => rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.conditions rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.body rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.result rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨-, -, H1⟩ := hc
  obtain ⟨H2, H3, H4⟩ := hF
  exact ⟨H2, H3, H4⟩

theorem rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.heads rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.heads rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.conditions rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.body rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.result rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "r" = r, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜) * (k2 : 𝕜)) (r := e ^ (k1 * k2)) (k1 * k2) (H1)
      (by push_cast; ring) (rfl)
  have hb1 : (e * x) ^ (k1 * k2) = e ^ (k1 * k2) * x ^ (k1 * k2) := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp3 := L.shift (v := e * x) (e := m + (k1 : 𝕜) * (k2 : 𝕜)) (r := P.pow (e * x) m
      * (e ^ (k1 * k2) * x ^ (k1 * k2))) 1 (k1 * k2) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2] at H8 ⊢
  have hz1 : (x ^ k2) ^ k1 = x ^ (k1 * k2) := by
    rw [← zpow_mul, show k2 * k1 = k1 * k2 by ring]
  have hn1 : I.ext.fn "Px" [x] ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination x ^ k2 * h)
  have hp4 := L.pow_eq_of_zpow_eq (v := x ^ k2 * I.ext.fn "Px" [x]) (e := (k1 : 𝕜)) (r := x ^ (k1 * k2)
      * I.ext.fn "Px" [x] ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show x ^ k2 * I.ext.fn "Px" [x] = x ^ k2 * I.ext.fn "Px" [x] by ring, mul_zpow, hz1])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.ext.fn "Px" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "Px" [x] ^ k1) k1 (hn1)
      (by ring) (rfl)
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨H4, hp3.1⟩, H7, hp5.1⟩, ⟨hp2.1, (zpow_ne_zero (k1 * k2) H1)⟩, ?_⟩
  have hx1 : e ^ (k1 * k2) ≠ 0 := (zpow_ne_zero (k1 * k2) H1)
  generalize I.ext.fn "Px" [x] = X1 at *
  generalize P.pow (e * x) m = X2 at *
  generalize x ^ k2 = X3 at *
  generalize e ^ (k1 * k2) = X4 at *
  generalize x ^ (k1 * k2) = X5 at *
  generalize X1 ^ k1 = X6 at *
  generalize I.ext.fn "u" [x] = X7 at *
  field_simp

theorem rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.heads rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.heads rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
