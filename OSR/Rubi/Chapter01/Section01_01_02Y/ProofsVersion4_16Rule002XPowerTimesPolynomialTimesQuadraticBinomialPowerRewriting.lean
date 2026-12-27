module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02Y.StatedVersion4_16Rule002
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.y: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.body rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.result rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, hc0, -⟩ := hc
  obtain ⟨⟨hD, -⟩, h4⟩ := hF
  have r := polynomialQuotient_mul_self_of_constant_coefficient_zero hP hQ hC (g := ⟨fun v => v, fun _ => True⟩) h1 h2
    (fun _ => ⟨trivial, rfl⟩) x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := m + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨p1.1, ⟨⟨s1, x, trivial⟩, r.1⟩⟩, h4⟩, hc0, ?_⟩
  generalize P.pow (a + b * x ^ 2) p = T at *
  field_simp
  linear_combination P.pow (c * x) m * T * r.2

theorem rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialCoefficient],
      fun E hE => rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialCoefficient],
      fun E hE => rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_02YVersion4_16Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl)⟩

end

end OSR.Rubi
