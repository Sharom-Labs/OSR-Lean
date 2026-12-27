module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_14.StatedRules001To003
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.14: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_02_14Rule002PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_14Rule002PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.heads rubi01_01_02_14Rule002PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_14Rule002PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_02_14Rule002PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_14Rule002PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.heads rubi01_01_02_14Rule002PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_14Rule002PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "n" = n,
      env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨⟨-, hD⟩, h4⟩, h5⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have q := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => c + d * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C c + .C d * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at q
  have p1 := L.shift (e := m + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨⟨⟨s1, x, trivial⟩, q.1⟩, p1.1⟩, h4⟩, h5⟩, ?_⟩
  linear_combination P.pow (c + d * x) m * P.pow (e + f * x) n * P.pow (a + b * x ^ 2) p * q.2

theorem rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_01_02_14Rule001PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads]) _ rfl)⟩

end

end OSR.Rubi
