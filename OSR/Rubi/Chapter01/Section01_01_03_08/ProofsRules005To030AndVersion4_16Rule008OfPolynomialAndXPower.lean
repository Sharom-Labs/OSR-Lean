module

public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules005To030AndVersion4_16Rule008
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated.heads rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated.heads rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.body rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.result rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨-, hq1, Ho1, Ho2, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H8)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2]
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(a2 * b1) / b2) ∧ I.lt 0 a2) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · exact hHo1
    · exact hHo2
  have hj1 := L.conj (-(a2 * b1) / b2 + b1 * P.pow x n) (a2 + b2 * P.pow x n) (-(a2
      * b1) / b2) a2 p hc_1 (by field_simp; ring)
  have hs_1 : -(a2 * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2 = (-(a2 * b1) / b2 + b1 * P.pow x n)
      * (a2 + b2 * P.pow x n) := by field_simp; ring
  have hp2 : P.powDefined (-(a2 * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2) p ∧ P.pow (-(a2
      * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2) p = P.pow (-(a2 * b1) / b2 + b1 * P.pow x n) p
      * P.pow (a2 + b2 * P.pow x n) p := by
    rw [hs_1]
    exact ⟨hj1.1.2 ⟨H12, H14⟩, hj1.2 (hj1.1.2 ⟨H12, H14⟩)⟩
  simp only [hp2.2]
  refine ⟨⟨⟨H9, H10⟩, hp1.1, hp2.1⟩, ?_⟩
  ring

theorem rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.conditions rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.body rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.result rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, hc0, -⟩ := hc
  obtain ⟨⟨hD, -⟩, h4⟩ := hF
  have r := polynomialQuotient_mul_self_of_constant_coefficient_zero hP hQ hC (g := ⟨fun v => v, fun _ => True⟩) h1 h2
    (fun _ => ⟨trivial, rfl⟩) x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := m + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨p1.1, ⟨⟨s1, x, trivial⟩, r.1⟩⟩, h4⟩, hc0, ?_⟩
  field_simp
  linear_combination P.pow (d * x) m * P.pow (a + b * P.pow x n) p * r.2

theorem rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialCoefficient],
      fun E hE => rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialCoefficient],
      fun E hE => rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl)⟩

end

end OSR.Rubi
