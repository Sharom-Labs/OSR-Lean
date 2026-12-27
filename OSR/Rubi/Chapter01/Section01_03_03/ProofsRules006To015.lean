module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules006To020
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.conditions rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.body rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.result rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -, ⟨j, rfl⟩, -, ⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩⟩ := hc
  obtain ⟨⟨hu, ⟨hR, hA⟩, h4⟩, ⟨-, hB⟩, h5⟩ := hF
  have h6 := L.pow.ne_zero _ _ h4
  have h7 := L.pow.ne_zero _ _ h5
  obtain ⟨h8, h9⟩ := mul_ne_zero_iff.1 h6
  have h10 := right_ne_zero_of_mul h7
  have hr := (hP _ _).1 h1
  have ha := (hP _ _).1 h2
  have hb := (hP _ _).1 h3
  have q1 := polynomialQuotient_of_product hQ
    (f := ⟨fun v => I.ext.fn "R" [v] * I.ext.fn "A" [v],
        fun v => I.ext.fnDefined "R" [v] ∧ I.ext.fnDefined "A" [v]⟩)
    hr ha (fun v => ⟨⟨(hr.choose_spec v).1, (ha.choose_spec v).1⟩, rfl⟩) ⟨x, h8⟩ x
  have q2 := polynomialQuotient_of_product hQ
    (f := ⟨fun v => I.ext.fn "R" [v] * I.ext.fn "B" [v],
        fun v => I.ext.fnDefined "R" [v] ∧ I.ext.fnDefined "B" [v]⟩)
    hr hb (fun v => ⟨⟨(hr.choose_spec v).1, (hb.choose_spec v).1⟩, rfl⟩) ⟨x, h8⟩ x
  dsimp only [Heads.polynomialQuotient] at q1 q2
  rw [q1.2, q2.2]
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h6 rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (j : 𝕜)) j h7 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h9 rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (e := (j : 𝕜)) j h10 rfl rfl
  have p5 := L.pow_eq_of_zpow_eq (e := (k : 𝕜) + j) (k + j) h8 (by push_cast; rfl) rfl
  rw [p1.2, p2.2, p3.2, p4.2, p5.2, mul_zpow, mul_zpow, zpow_add₀ h8]
  refine ⟨?_, by ring⟩
  exact ⟨⟨⟨hu, hR, p5.1⟩, ⟨⟨⟨x, hR, hA⟩, s1⟩, q1.1⟩, p3.1⟩, ⟨⟨⟨x, hR, hB⟩, s1⟩, q2.1⟩, p4.1⟩

theorem rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient],
      fun E hE => rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads]) _ rfl)⟩

theorem rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient],
      fun E hE => rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads]) _ rfl)⟩

theorem rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.conditions rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.body rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.result rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "q" = q at *
  obtain ⟨⟨j, rfl⟩, -, ⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩⟩ := hc
  obtain ⟨⟨hu, hR, hA⟩, ⟨-, hB⟩, h5⟩ := hF
  have h7 := L.pow.ne_zero _ _ h5
  obtain ⟨h8, h10⟩ := mul_ne_zero_iff.1 h7
  have hr := (hP _ _).1 h1
  have ha := (hP _ _).1 h2
  have hb := (hP _ _).1 h3
  have q1 := polynomialQuotient_of_product hQ
    (f := ⟨fun v => I.ext.fn "R" [v] * I.ext.fn "A" [v],
        fun v => I.ext.fnDefined "R" [v] ∧ I.ext.fnDefined "A" [v]⟩)
    hr ha (fun v => ⟨⟨(hr.choose_spec v).1, (ha.choose_spec v).1⟩, rfl⟩) ⟨x, h8⟩ x
  have q2 := polynomialQuotient_of_product hQ
    (f := ⟨fun v => I.ext.fn "R" [v] * I.ext.fn "B" [v],
        fun v => I.ext.fnDefined "R" [v] ∧ I.ext.fnDefined "B" [v]⟩)
    hr hb (fun v => ⟨⟨(hr.choose_spec v).1, (hb.choose_spec v).1⟩, rfl⟩) ⟨x, h8⟩ x
  dsimp only [Heads.polynomialQuotient] at q1 q2
  rw [q1.2, q2.2]
  have p2 := L.pow_eq_of_zpow_eq (e := (j : 𝕜)) j h7 rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (e := (j : 𝕜)) j h10 rfl rfl
  have p5 := L.pow_eq_of_zpow_eq (e := (j : 𝕜) + 1) (j + 1) h8 (by push_cast; rfl) rfl
  rw [p2.2, p4.2, p5.2, mul_zpow, zpow_add_one₀ h8]
  refine ⟨?_, by ring⟩
  exact ⟨⟨⟨hu, hR, p5.1⟩, ⟨⟨x, hR, hA⟩, s1⟩, q1.1⟩, ⟨⟨⟨x, hR, hB⟩, s1⟩, q2.1⟩, p4.1⟩

theorem rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient],
      fun E hE => rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads]) _ rfl)⟩

theorem rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient],
      fun E hE => rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads]) _ rfl)⟩

theorem rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated.conditions rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated.body rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated.result rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "p" = p at *
  exact hF

theorem rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated.heads rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated.heads, Heads.isPolynomial, Heads.polynomialDegree],
      fun E _ => rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated.heads rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated.heads, Heads.isPolynomial, Heads.polynomialDegree],
      fun E _ => rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated.conditions rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated.body rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated.result rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "p" = p at *
  exact hF

theorem rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated.heads rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated.heads, Heads.isPolynomial, Heads.polynomialDegree],
      fun E _ => rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated.heads rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated.heads, Heads.isPolynomial, Heads.polynomialDegree],
      fun E _ => rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
