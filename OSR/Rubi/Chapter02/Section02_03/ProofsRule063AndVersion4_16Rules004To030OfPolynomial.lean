module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To106AndUnreleasedRule107AndVersion4_16Rules004To030
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.ExponentialBases

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting.conditions rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting.body rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting.result rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "F" = F,
      env "u0" = u0, env "u1" = u1, env "p" = p, env "c" = c, env "d" = d, env "v0" = v0,
      env "v1" = v1, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hn1 : P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * P.pow F (u0 + u1
      * x)) (e := (k1 : 𝕜)) (r := (P.pow F (u0 + u1 * x) * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * P.pow F (u0 + u1 * x) = (P.pow F (u0 + u1 * x) * b + a) by ring, ])
  have hn2 : P.pow F (v0 + v1 * x)
      * d + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H14) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * P.pow F (v0 + v1
      * x)) (e := (k2 : 𝕜)) (r := (P.pow F (v0 + v1 * x) * d + c) ^ k2) k2 (L.pow.ne_zero _ _ H14)
      (by ring) (by
      rw [show c + d * P.pow F (v0 + v1 * x) = (P.pow F (v0 + v1 * x) * d + c) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H10, ⟨H11, hp1.1⟩, H13, hp2.1⟩, ?_⟩
  ring

theorem rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting.heads rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting.heads], fun E _ => rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting.heads rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["u0", "u1", "v0", "v1"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting.heads], fun E _ => rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated.conditions rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated.body rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated.result rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "F" = F, env "c" = c, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨-, ⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  exact ⟨⟨H5, H6, H7⟩, H8⟩

theorem rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated.heads rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated.heads rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated.heads, Heads.isPolynomial],
      fun E _ => rubi02_03Version4_16Rule004PolynomialTimesFunctionPowerTimesExpUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting.conditions rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting.body rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting.result rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "F" = F, env "c" = c, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨-, ⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.ext.fn "u" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "u" [x] ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨H8, H5, H6, hp1.1⟩, ?_⟩
  ring

theorem rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting.heads rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting.heads, Heads.isPolynomial], fun E _ => rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting.heads rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi02_03Version4_16Rule005PolynomialTimesFunctionPowerTimesExpRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated.conditions rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated.body rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated.result rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b at *
  obtain ⟨-, H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  exact ⟨H3, H4, H5⟩

theorem rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated.heads rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated.heads, Heads.isPolynomial],
      fun E _ => rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated.heads rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated.heads, Heads.isPolynomial],
      fun E _ => rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
