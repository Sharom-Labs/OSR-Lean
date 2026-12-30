module

public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsOfWrittenAffinePowerNormalizations
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Normalize the affine slope without changing the sign of the base -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem real_power_div_abs_scale {u d p : ℝ} (hd : d ≠ 0)
    (hu : PowerExtension.real.powDefined u p) :
    PowerExtension.real.powDefined (u / |d|) p ∧
      |d| ^ p * (u / |d|) ^ p = u ^ p := by
  have h := abs_pos.mpr hd
  have he : |d| * (u / |d|) = u := by field_simp
  rcases hu with hp | ⟨hn, k, hk⟩
  · have hv := div_pos hp h
    refine ⟨Or.inl hv, ?_⟩
    rw [← Real.mul_rpow h.le hv.le, he]
  · refine ⟨Or.inr ⟨div_ne_zero hn h.ne', k, hk⟩, ?_⟩
    rw [hk, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← mul_zpow, he]

namespace SlopeMagnitudeNormalization

def affinePower (a b p : String) : Expr :=
  .pow (.app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))) (.var p)

def slopeMagnitude (b : String) : Expr := .app1 .abs (.var b)

def unitSlopePower (a b p : String) : Expr :=
  .pow (.app2 .div (.app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))) (slopeMagnitude b)) (.var p)

end SlopeMagnitudeNormalization

open SlopeMagnitudeNormalization

/-- Keep the sign of the written affine base; divide it by the magnitude of its nonzero slope. -/
def rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted with
    id := rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted.id ++ "BySlopeMagnitude"
    result := .app2 .mul (.pow (slopeMagnitude "d") (.var "n")) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (affinePower "a" "b" "m") (unitSlopePower "c" "d" "n")) (affinePower "e" "f" "p"))]
    conditions := [.ne (.var "d") (.int 0)] }

def rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads : List HeadSemantics := []

/-- Real slope normalization is defined throughout the written source domain. -/
theorem rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hd : env "d" ≠ 0 := by
    simp only [rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds,
      TermIsDefined, exprValue, FieldInterpretation.withHeadInterpretation, Int.cast_zero, true_and] at hc
    tauto
  simp only [rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule077ThreeLinearPowersRewriting, affinePower, unitSlopePower, slopeMagnitude,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, ite_true,
    ite_false, true_and, and_true, false_and, false_or, Bool.false_eq_true,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, PowerExtension.realWithHeads] at hF ⊢
  obtain ⟨hD, heq⟩ := real_power_div_abs_scale hd hF.1.2
  have hp := abs_pos.mpr hd
  have h0 := hp.ne'
  simp only [PowerExtension.real] at hD
  refine ⟨by tauto, Or.inl hp, ?_⟩
  rw [← heq]
  ring

/-- Keep the sign of the written affine base; divide it by the magnitude of its nonzero slope. -/
def rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted with
    id := rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted.id ++ "BySlopeMagnitude"
    result := .app2 .mul (.pow (slopeMagnitude "f") (.var "p")) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (affinePower "a" "b" "m") (affinePower "c" "d" "n")) (unitSlopePower "e" "f" "p"))]
    conditions := [.ne (.var "f") (.int 0)] }

def rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads : List HeadSemantics := []

/-- Real slope normalization is defined throughout the written source domain. -/
theorem rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hd : env "f" ≠ 0 := by
    simp only [rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds,
      TermIsDefined, exprValue, FieldInterpretation.withHeadInterpretation, Int.cast_zero, true_and] at hc
    tauto
  simp only [rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule079ThreeLinearPowersRewriting, affinePower, unitSlopePower, slopeMagnitude,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, ite_true,
    ite_false, true_and, and_true, false_and, false_or, Bool.false_eq_true,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, PowerExtension.realWithHeads] at hF ⊢
  obtain ⟨hD, heq⟩ := real_power_div_abs_scale hd hF.2
  have hp := abs_pos.mpr hd
  have h0 := hp.ne'
  simp only [PowerExtension.real] at hD
  refine ⟨by tauto, Or.inl hp, ?_⟩
  rw [← heq]
  ring

/-- Keep the sign of the written affine base; divide it by the magnitude of its nonzero slope. -/
def rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted with
    id := rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted.id ++ "BySlopeMagnitude"
    result := .app2 .mul (.pow (slopeMagnitude "d") (.var "n")) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (affinePower "a" "b" "m") (unitSlopePower "c" "d" "n")) (affinePower "e" "f" "p"))]
    conditions := [.ne (.var "d") (.int 0)] }

def rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads : List HeadSemantics := []

/-- Real slope normalization is defined throughout the written source domain. -/
theorem rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hd : env "d" ≠ 0 := by
    simp only [rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds,
      TermIsDefined, exprValue, FieldInterpretation.withHeadInterpretation, Int.cast_zero, true_and] at hc
    tauto
  simp only [rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule080ThreeLinearPowersRewriting, affinePower, unitSlopePower, slopeMagnitude,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, ite_true,
    ite_false, true_and, and_true, false_and, false_or, Bool.false_eq_true,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, PowerExtension.realWithHeads] at hF ⊢
  obtain ⟨hD, heq⟩ := real_power_div_abs_scale hd hF.1.2
  have hp := abs_pos.mpr hd
  have h0 := hp.ne'
  simp only [PowerExtension.real] at hD
  refine ⟨by tauto, Or.inl hp, ?_⟩
  rw [← heq]
  ring

end OSR.Rubi
