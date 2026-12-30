module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedLocallyConstantFactor
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! For negative `d` the original normalization changes the sign of the
radicand. Normalize by `|d|` instead to preserve the real source domain. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- Keep the original expression without the additional logarithm test. -/
def rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingAsPrinted : CalculusRule := { rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewriting with
  id := "integration.rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m:17"
  conditions := rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewriting.conditions.tail }

private def negativeOffsetSample (v : String) : ℝ :=
  if v = "d" then -1 else if v = "e" then 2 else if v = "n" then 0 else 1

def rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `d = −1`, `e = 2`, and `x = 1`, the original radical is positive,
but the written residual divides by the square root of a negative number. -/
theorem rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingAsPrinted_not_holds_real : ¬ rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingAsPrinted.heads .real := by
  intro H
  obtain ⟨E, he⟩ := exists_admits_of_allHeadsHaveMeaning _ _ H.1
  have hproof := H.2 E he
  let r := rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl negativeOffsetSample 1 ?_ ?_
    (r.integrals.head!) (by simp [r, rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingAsPrinted, rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewriting]) ?_ hproof
  · intro c hc
    simp only [r, rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingAsPrinted, rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewriting, List.tail, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> real_defined [negativeOffsetSample]
  · have h : Continuous (fun x : ℝ => -1 + 2 * x ^ 2) := by fun_prop
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < -1 + 2 * 1 ^ 2 by norm_num)),
      lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx hpos
    real_defined [r, rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingAsPrinted, rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewriting, negativeOffsetSample, Function.update, FieldInterpretation.real,
      PowerExtension.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.rpow_natCast, Real.rpow_neg_one, Real.rpow_zero, intValue_real_two,
      intValue_real_neg_one, hx, hx.le, (Real.sqrt_pos.2 hx).ne', hpos]
  · real_defined [r, rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingAsPrinted, rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewriting, negativeOffsetSample, Function.update,
      FieldInterpretation.real, PowerExtension.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, intValue_real_two, intValue_real_neg_one]

/-- Divide both radicands by a positive scale, leaving the source intact. -/
def rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingWithPositiveNormalizer : CalculusRule := { rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingAsPrinted with
  id := "integration.rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingWithPositiveNormalizer"
  result := (.app2 .mul (.pow (.app2 .root (.app1 .abs (.var "d")) (.int 2)) (.int (-1))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .root (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app1 .abs (.var "d")) (.int (-1)))) (.int 2)) (.int (-1)))))] }

def rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingWithPositiveNormalizer.heads : List HeadSemantics := []

theorem rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingWithPositiveNormalizer_holds_real : rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingWithPositiveNormalizer.HoldsForAllExponentsWithHeads rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingWithPositiveNormalizer.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingWithPositiveNormalizer.heads], fun E _ => ?_⟩
  apply (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide)
  intro env hc x hF
  simp only [rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingWithPositiveNormalizer, rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewritingAsPrinted, rubi03_01_03Rule017LinearInLogOfXPowerOverSqrtQuadraticBinomialRewriting, List.tail,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    evalWithPowers, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, FieldInterpretation.real,
    PowerExtension.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.rpow_natCast, Real.rpow_neg_one, Real.rpow_two, mul_one, one_mul] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨hd, _⟩ := hc
  have hpos := abs_pos.mpr hd
  have hnorm : √|d| ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hscale : 0 < |d|⁻¹ := inv_pos.2 hpos
  have hR : 0 < d + e * x ^ 2 := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hF.2.2))
  have hS := mul_pos hR hscale
  have hroot := Real.sqrt_mul hR.le (|d|⁻¹)
  rw [Real.sqrt_inv] at hroot
  repeat' apply And.intro
  all_goals try (solve | assumption | simp_all [intValue_real_two, hS.le, (Real.sqrt_pos.2 hS).ne'])
  rw [hroot, mul_inv, inv_inv]
  field_simp

end OSR.Rubi
