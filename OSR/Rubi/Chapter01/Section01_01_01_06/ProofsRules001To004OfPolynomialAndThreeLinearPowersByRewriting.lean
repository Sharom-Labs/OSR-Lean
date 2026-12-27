module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_06.StatedRules001To007
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_01_06Rule004PolynomialTimesThreeLinearPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule004PolynomialTimesThreeLinearPowersUnevaluated.heads rubi01_01_01_06Rule004PolynomialTimesThreeLinearPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_06Rule004PolynomialTimesThreeLinearPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_01_06Rule004PolynomialTimesThreeLinearPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule004PolynomialTimesThreeLinearPowersUnevaluated.heads rubi01_01_01_06Rule004PolynomialTimesThreeLinearPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_06Rule004PolynomialTimesThreeLinearPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting.conditions rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting.body rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting.result rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨-, hq1, rfl, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hc_1 : (∃ k : ℤ, m = k) ∨ (I.lt 0 (-(b * c) / d) ∧ I.lt 0 c) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · exact hHo1
    · exact hHo2
  have hj1 := L.conj (-(b * c) / d + b * x) (c + d * x) (-(b
      * c) / d) c m hc_1 (by field_simp; ring)
  have hs_1 : -(b * c) / d * c + b * d * x ^ 2 = (-(b * c) / d + b * x) * (c + d
      * x) := by field_simp; ring
  have hp1 : P.powDefined (-(b * c) / d * c + b * d * x ^ 2) m ∧ P.pow (-(b * c) / d * c + b * d
      * x ^ 2) m = P.pow (-(b * c) / d + b * x) m * P.pow (c + d * x) m := by
    rw [hs_1]
    exact ⟨hj1.1.2 ⟨H8, H9⟩, hj1.2 (hj1.1.2 ⟨H8, H9⟩)⟩
  simp only [hp1.2]
  refine ⟨⟨⟨H7, hp1.1⟩, H10⟩, ?_⟩
  ring

theorem rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting.heads rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting.heads rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.conditions rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.body rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.result rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨⟨-, hD⟩, h4⟩, h5⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have q := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => a + b * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C a + .C b * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at q
  have p1 := L.shift (e := m + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨⟨⟨s1, x, trivial⟩, q.1⟩, p1.1⟩, h4⟩, h5⟩, ?_⟩
  linear_combination P.pow (a + b * x) m * P.pow (c + d * x) n * P.pow (e + f * x) p * q.2

theorem rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.heads rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.heads]) _ rfl)⟩

theorem rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.heads rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_01_01_06Rule003PolynomialTimesThreeLinearPowersRewriting.heads]) _ rfl)⟩

end

end OSR.Rubi
