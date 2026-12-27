module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_05.StatedRule001AndVersion4_16Rule002
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluated.heads rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluated.heads rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨-, h4⟩ := hF
  have r := polynomialQuotient_mul_self_of_constant_coefficient_zero hP hQ hC (g := ⟨fun v => v, fun _ => True⟩) h1 h2
    (fun _ => ⟨trivial, rfl⟩) x
  dsimp only [Heads.polynomialQuotient] at r
  refine ⟨⟨⟨⟨s1, x, trivial⟩, r.1⟩, h4⟩, ?_⟩
  linear_combination P.pow (a + b * x ^ 2 + c * x ^ 4) p * r.2

theorem rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialCoefficient],
      fun E hE => rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialCoefficient],
      fun E hE => rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05Version4_16Rule002PolynomialTimesQuarticTrinomialPowerRewriting.heads]) _ rfl)⟩

end

end OSR.Rubi
