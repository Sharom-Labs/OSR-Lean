module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedRule011
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.DefinedCondition

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients.conditions rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients.body rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients.result rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hv hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f,
      env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -, -, hc0, -, -, -, -⟩ := hc
  have Hr : I.rootDefined (-1 * a * c) 2 := by tauto
  obtain ⟨h1, h2⟩ := hF
  have h3 := Hr
  have h4 := L.root_sq _ h3
  have h5 := L.pow.ne_zero _ _ h1
  generalize I.root (-1 * a * c) 2 = s at *
  have e1 : (-1 * s + c * x) * (s + c * x) = c * (a + c * x ^ 2) := by linear_combination -h4
  have h6 := e1 ▸ mul_ne_zero hc0 h5
  obtain ⟨h7, h8⟩ := mul_ne_zero_iff.1 h6
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h7 rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h8 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hc0 rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h5 rfl rfl
  have h9 := zpow_ne_zero k hc0
  rw [p1.2, p2.2, p3.2, p4.2, ← mul_zpow, e1, mul_zpow]
  refine ⟨⟨⟨⟨h3, p1.1⟩, h3, p2.1⟩, h2⟩, ⟨p3.1, h9⟩, ?_⟩
  generalize c ^ k = C at *
  field_simp

theorem rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients.heads rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients.heads],
    fun E _ => rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients.heads rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients.heads],
    fun E _ => rubi01_02_01_04Rule011QuadraticBinomialPowerTimesQuadraticPowerRewritingAnyCoefficients_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end OSR.Rubi
