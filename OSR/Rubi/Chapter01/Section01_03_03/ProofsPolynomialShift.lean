module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules001To018
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules006To020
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

/-! # Rubi section 1.3.3: shifts that remove a term of a polynomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_03_03Rule008PolynomialPowerSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_03Rule008PolynomialPowerSubstitution.conditions rubi01_03_03Rule008PolynomialPowerSubstitution.body rubi01_03_03Rule008PolynomialPowerSubstitution.result rubi01_03_03Rule008PolynomialPowerSubstitution.integrals rubi01_03_03Rule008PolynomialPowerSubstitution.substs := by
  refine L.substitutionHolds_of_inverse_function fun env hc t hF => ?_
  simp only [rubi01_03_03Rule008PolynomialPowerSubstitution, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero,
    ConditionHoldsWithPowers, List.mem_singleton, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  obtain ⟨-, hc⟩ := hc
  have hc' := And.intro hc.1 (And.intro hc.2.1 (hc.2.2.elim id (L.pow.ne_zero _ _)))
  have hpw := (L.pow_eq_of_zpow_eq (e := -1) (-1) hc'.2.2 (by push_cast; ring) (zpow_neg_one _)).2
  simp only [hpw]
  generalize hS : I.ext.bind _ _ _ * (_)⁻¹ = S at *
  refine ⟨fun v => v + S, fun s => s + -1 * S, 1, 1, (hasDerivAt_id' t).add_const _, by fun_prop, by ring,
    fun v => rfl, fun v _ => hc', fun s h => ?_, ?_, fun v _ Φ => (one_mul _).symm⟩
  · simp only [hc'.1.1, hc'.1.2, hc'.2.1, hc'.2.2, true_or, not_false_eq_true, true_and, and_true]
    exact h
  · simp only [show ∀ u : 𝕜, t + u + -1 * u = t from fun u => by ring, one_mul, mul_one]

theorem rubi01_03_03Rule008PolynomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule008PolynomialPowerSubstitution.heads rubi01_03_03Rule008PolynomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule008PolynomialPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_03_03Rule008PolynomialPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_03Rule008PolynomialPowerSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_03Rule008PolynomialPowerSubstitution.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_03Rule008PolynomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_03_03Rule008PolynomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule008PolynomialPowerSubstitution.heads rubi01_03_03Rule008PolynomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule008PolynomialPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_03_03Rule008PolynomialPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_03Rule008PolynomialPowerSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_03Rule008PolynomialPowerSubstitution.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_03Rule008PolynomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.conditions rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.body rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.result rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.integrals rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.substs := by
  refine L.substitutionHolds_of_inverse_function fun env hc t hF => ?_
  simp only [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero,
    ConditionHoldsWithPowers, List.mem_singleton, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  obtain ⟨-, -, hc⟩ := hc
  have hc' := And.intro hc.1 (And.intro hc.2.1 (hc.2.2.elim id (L.pow.ne_zero _ _)))
  have hpw := (L.pow_eq_of_zpow_eq (e := -1) (-1) hc'.2.2 (by push_cast; ring) (zpow_neg_one _)).2
  simp only [hpw]
  generalize hS : I.ext.bind _ _ _ * (_)⁻¹ = S at *
  refine ⟨fun v => v + S, fun s => s + -1 * S, 1, 1, (hasDerivAt_id' t).add_const _, by fun_prop, by ring,
    fun v => rfl, fun v _ => hc', fun s h => ?_, ?_, fun v _ Φ => (one_mul _).symm⟩
  · simp only [hc'.1.1, hc'.1.2, hc'.2.1, hc'.2.2, true_or, not_false_eq_true, true_and, and_true]
    exact h
  · simp only [show ∀ u : 𝕜, t + u + -1 * u = t from fun u => by ring, one_mul, mul_one]

theorem rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads]) _ rfl)⟩

theorem rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
