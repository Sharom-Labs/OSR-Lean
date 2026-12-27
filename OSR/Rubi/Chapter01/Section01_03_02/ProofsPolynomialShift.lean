module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.StatedRules004To005
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseSubstitution
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.3.2: shifts that remove a term of a polynomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution.conditions rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution.body rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution.result rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution.integrals rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution.substs := by
  refine L.substitutionHolds_of_inverse_function fun env hc t hF => ?_
  simp only [rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero,
    ConditionHoldsWithPowers, List.mem_singleton, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  refine ⟨fun v => v + -1 * I.ext.fn "S" [env "a", env "d", env "b", env "e", env "c"], fun s => s + I.ext.fn "S" [env "a", env "d", env "b", env "e", env "c"], 1, 1, (hasDerivAt_id' t).add_const _, by fun_prop, by ring,
    fun v => rfl, fun v _ => hc.2.1.1.1, fun s h => ?_, ?_, fun v _ Φ => (one_mul _).symm⟩
  · simp only [hc.2.1.1.1, true_and, and_true]
    exact h
  · simp only [show ∀ u : 𝕜, t + -1 * u + u = t from fun u => by ring, one_mul, mul_one]

theorem rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution.heads rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution.heads rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution.conditions rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution.body rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution.result rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution.integrals rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution.substs := by
  refine L.substitutionHolds_of_inverse_function fun env hc t hF => ?_
  simp only [rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero,
    ConditionHoldsWithPowers, List.mem_singleton, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  refine ⟨fun v => v + -1 * I.ext.fn "S" [env "a", env "d", env "b", env "e"], fun s => s + I.ext.fn "S" [env "a", env "d", env "b", env "e"], 1, 1, (hasDerivAt_id' t).add_const _, by fun_prop, by ring,
    fun v => rfl, fun v _ => hc.2.1.1.1, fun s h => ?_, ?_, fun v _ Φ => (one_mul _).symm⟩
  · simp only [hc.2.1.1.1, true_and, and_true]
    exact h
  · simp only [show ∀ u : 𝕜, t + -1 * u + u = t from fun u => by ring, one_mul, mul_one]

theorem rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution.heads rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution.heads rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
