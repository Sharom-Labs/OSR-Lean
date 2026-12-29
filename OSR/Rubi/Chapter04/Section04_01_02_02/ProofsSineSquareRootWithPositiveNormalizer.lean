module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedLocallyConstantFactor
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! A positive normalization of `d sin(e + f x)` preserves the real source
when both `d` and the sine are negative. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- Keep the printed discriminant test but not the extra logarithm test. -/
def rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingAsPrinted : CalculusRule := { rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting with
  id := "integration.rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:76"
  conditions := .ne (.app2 .sub (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0) ::
    rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting.conditions.tail }

def rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingAsPrinted.heads : List HeadSemantics := []

private def negativeSineSample (v : String) : ℝ :=
  if v = "d" then -1 else if v = "e" then 0 else if v = "a" then 2 else 1

/-- At `x = −1`, `d = −1`, `e = 0`, `a = 2` and unit `b`, `f`, `g`,
the original radical is positive but the written residual takes the square root of a negative sine. -/
theorem rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingAsPrinted_not_holds_real : ¬ rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingAsPrinted.heads .real := by
  intro H
  obtain ⟨E, he⟩ := exists_admits_of_allHeadsHaveMeaning _ _ H.1
  have hp := H.2 E he
  let r := rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl negativeSineSample (-1) ?_ ?_
    (r.integrals.head!) (by simp [r, rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingAsPrinted, rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting]) ?_ hp
  · intro c hc
    simp only [r, rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingAsPrinted, rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting, List.tail, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> real_defined [negativeSineSample, FieldInterpretation.real,
      PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.rpow_two]
  · have hs : Real.sin (-1) < 0 := by simpa only [Real.sin_neg, neg_lt_zero] using sin_one_pos
    have hc : 0 < Real.cos (-1) := by simpa only [Real.cos_neg] using Real.cos_one_pos
    filter_upwards [Real.continuous_sin.continuousAt.eventually (Iio_mem_nhds hs),
      Real.continuous_cos.continuousAt.eventually (lt_mem_nhds hc)] with x hx hy
    have ha : 0 < 2 + Real.sin x := by linarith [Real.neg_one_le_sin x]
    real_defined [r, rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingAsPrinted, rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting, negativeSineSample, Function.update, FieldInterpretation.real,
      PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, intValue_real_two,
      intValue_real_neg_one, hy.le, hx.le, ha.ne', (Real.sqrt_pos.2 (neg_pos.mpr hx)).ne']
  · real_defined [r, rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingAsPrinted, rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting, negativeSineSample, Function.update, FieldInterpretation.real,
      PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, intValue_real_two,
      intValue_real_neg_one, Real.sin_neg, sin_one_pos.not_ge]

/-- Scale the residual radical by `|d|`, not `d`; the integrand is unchanged. -/
def rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingWithPositiveNormalizer : CalculusRule :=
  let sineAngle : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))
  let sineFactor : Expr := .app1 .sin sineAngle
  let scaleAbs : Expr := .app1 .abs (.var "d")
  { rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingAsPrinted with
  id := "integration.rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingWithPositiveNormalizer"
  result := .app2 .mul (.pow (.app2 .root scaleAbs (.int 2)) (.int (-1))) (.var "osrIntegral1")
  integrals := [("osrIntegral1", .app2 .mul
    (.app2 .root (.app2 .mul (.var "g") (.app1 .cos sineAngle)) (.int 2))
    (.pow (.app2 .mul
      (.app2 .root (.app2 .mul (.app2 .mul (.var "d") sineFactor) (.pow scaleAbs (.int (-1)))) (.int 2))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") sineFactor))) (.int (-1))))] }

def rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingWithPositiveNormalizer.heads : List HeadSemantics := []

theorem rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingWithPositiveNormalizer_holds_real : rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingWithPositiveNormalizer.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingWithPositiveNormalizer.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingWithPositiveNormalizer.heads], fun E _ => ?_⟩
  apply (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide)
  intro env hc x hF
  simp only [rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingWithPositiveNormalizer, rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewritingAsPrinted, rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting, List.tail,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    evalWithPowers, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, FieldInterpretation.real,
    PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.rpow_natCast,
    Real.rpow_neg_one, Real.rpow_two, mul_one, one_mul] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  generalize Real.sin (e + f * x) = s at hF ⊢
  obtain ⟨_, hd, _⟩ := hc
  have hpos := abs_pos.mpr hd
  have hnorm : √|d| ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hscale : 0 < |d|⁻¹ := inv_pos.2 hpos
  have hr := left_ne_zero_of_mul hF.2.2
  have hl := right_ne_zero_of_mul hF.2.2
  have hR : 0 < d * s := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr))
  have hS := mul_pos hR hscale
  have hRs : 0 < √(d * s * |d|⁻¹) := Real.sqrt_pos.2 hS
  have hroot := Real.sqrt_mul hR.le (|d|⁻¹)
  rw [Real.sqrt_inv] at hroot
  repeat' apply And.intro
  all_goals try (solve | assumption | simp_all [intValue_real_two, hS.le, hRs.ne', hl])
  rw [hroot]
  simp only [mul_inv, inv_inv]
  field_simp

end OSR.Rubi
