module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRule099
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsRule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm -- shake: keep (proof discovery)
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticPiLinearRatio
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.RealRootSigns

/-!
# `√(d + e x)/(√(f + g x) √(a + b x + c x²))` over ℝ

The closed form with an elliptic integral of the third kind holds with a constant factor for the signs of the coefficients that keep the
amplitude real. The printed result takes the square root of a linear function that is negative there.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- RUBI 1.2.1.3 #99 with a constant factor in place of the quotient of four roots, for the signs of the coefficients with which the elliptic
integral has a value wherever the integrand has one. -/
def rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormConstantFactorCorrected : CalculusRule := { rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm with
  id := rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm.id ++ "ConstantFactorCorrected"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-4)) (.var "c")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.var "g"))))) (.pow (.app2 .mul (.var "g") (.app2 .root (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "e") (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2))))))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "g") (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2)))))))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "g") (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "e") (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2))))))) (.int (-1)))), (.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "e") (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2)))))) (.int 2)) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "g") (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2)))))) (.int 2)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "e") (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2))))))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "g") (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2))))))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "g") (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2))))))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "e") (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2))))))) (.int (-1))))])))
  conditions := rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm.conditions ++ [.gt (.int 0) (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.var "g"))))),
    .gt (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "g") (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2)))))))) (.int 0),
    .gt (.int 0) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "e") (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2)))))))]
  description := "Rubi 4.17.3.0 1.2.1.3 #99, with a constant factor and the signs of the coefficients that make the elliptic integral real" }

/-- The heads `rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormConstantFactorCorrected` uses, with their registered meanings. -/
def rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormConstantFactorCorrected.heads : List HeadSemantics := [OSR.Heads.ellipticPi]

/-- Instance: `a = 0`, `b = 2`, `c = 1`, `d = e = g = -1`, `f = 1`, at `x = -3`. -/
theorem rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormConstantFactorCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormConstantFactorCorrected.heads rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormConstantFactorCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormConstantFactorCorrected.heads, Heads.ellipticPi], fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormConstantFactorCorrected, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvPi, hdPi, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  simp only [← mul_inv_rev] at hF ⊢
  simp only [← sub_eq_add_neg, ← div_eq_mul_inv] at hcs hF ⊢
  obtain ⟨e0, g0, -, c0, hD, -, ⟨-, hY⟩, ⟨-, hX⟩, -, -, hE0, ⟨-, hY1⟩, -, hX1⟩ := hcs
  have hq := Real.sq_sqrt (show 0 ≤ b ^ 2 - 4 * a * c by linarith)
  have q0 := Real.sqrt_nonneg (b ^ 2 - 4 * a * c)
  generalize √(b ^ 2 - 4 * a * c) = q at *
  have hX := Real.sqrt_ne_zero'.1 hX
  have hY := Real.sqrt_ne_zero'.1 hY
  have hX1 := sub_neg.2 hX1
  have h : ∀ᶠ v in 𝓝 t, 0 < d + e * v ∧ 0 < f + g * v ∧ 0 < a + b * v + c * v ^ 2 := by
    filter_upwards [hF.1.eventually_nhds, hF.2.2] with v h1 h2
    have := ne_zero_of_or_pow_neg_one_defined_real h2 fun h => mul_ne_zero h.1 h.2
    exact ⟨linear_pos_of_near (.inr e0) h1, pos_of_sqrt_ne (left_ne_zero_of_mul this), pos_of_sqrt_ne (right_ne_zero_of_mul this)⟩
  have w0 : 0 < c * (2 * c * d - e * (b + q)) * (2 * c * f - g * (b - q)) := by nlinarith [mul_pos hX hY1]
  have Y0 : 2 * c * f - g * (b - q) ≠ 0 := right_ne_zero_of_mul hY1.ne'
  have dom := h.mono fun v hv => And.intro hv (hasDerivAt_ellipticPi_arcsin_linear_ratio hq q0 g0 hX hY hX1 hY1 hE0 hv.1 hv.2.1 hv.2.2)
  have hz : ∀ v, -1 ≤ √(2 * c * d - e * (b + q)) * √(f + g * v) / (√(2 * c * f - g * (b + q)) * √(d + e * v)) := fun v =>
    neg_one_lt_zero.le.trans (by positivity)
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals with_reducible first
      | exact hD
      | exact w0.le
      | exact .inl ⟨g0, (Real.sqrt_pos.2 w0).ne'⟩
      | exact .inl ⟨g0, hX.ne'⟩
      | exact .inl ⟨Y0, hX.ne'⟩
      | exact (sub_pos.1 hX).le
      | exact (sub_pos.1 hY).le
      | exact dom.mono fun v h => h.1.1.le
      | exact dom.mono fun v h => h.1.2.1.le
      | exact dom.mono fun v h => .inl ⟨(Real.sqrt_pos.2 hY).ne', (Real.sqrt_pos.2 h.1.1).ne'⟩
      | exact dom.mono fun v h => h.2.2.2
      | exact .of_forall hz
      | exact dom.mono fun v h => h.2.1
  · refine (dom.self_of_nhds.2.2.1.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv (div_eq_mul_inv _ _).symm
    dsimp only
    ring

/-- The sample `a = 0`, `e = g = -1`, `f = 2`, and 1 for the other coefficients. -/
def ellipticPiQuadraticSample : String → ℝ := fun s => if s = "a" then 0 else if s = "e" then -1 else if s = "f" then 2 else if s = "g" then -1 else 1

/-- The printed rule fails over ℝ at `a = 0`, `b = c = d = 1`, `e = g = -1`, `f = 2` and `x = -2`: the integrand is defined there, and the
printed result takes the square root of `b - √(b² - 4 a c) + 2 c x = -4`. -/
theorem rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm_not_holds_real : ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm.heads rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : ∀ c ∈ rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) ellipticPiQuadraticSample c := by
    norm_num [rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm, ellipticPiQuadraticSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, K.pow_two, K.pow_neg_one, intValue?_two_real, intValue?_neg_one_real]
  have hF : ∀ᶠ v in 𝓝 (-2 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update ellipticPiQuadraticSample "x" v) rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm.body := by
    filter_upwards [Iio_mem_nhds (show (-2 : ℝ) < -1 by norm_num)] with x hx
    have hx : x < -1 := hx
    have h1 : 0 < 1 + -x := by linarith
    have h2 : 0 < 2 + -x := by linarith
    have h3 : 0 < x + x ^ 2 := by nlinarith
    norm_num [rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm, ellipticPiQuadraticSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, intValue?_neg_one_real, intValue?_two_real, h1.le, h2.le, h3.le, (Real.sqrt_pos.2 h2).ne', (Real.sqrt_pos.2 h3).ne']
  have bad := (h.2 E hE ellipticPiQuadraticSample hc (-2) hF).1.self_of_nhds
  norm_num [rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm, ellipticPiQuadraticSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    K.pow_neg_one, K.pow_two, intValue?_neg_one_real, intValue?_two_real] at bad

end OSR.Rubi
