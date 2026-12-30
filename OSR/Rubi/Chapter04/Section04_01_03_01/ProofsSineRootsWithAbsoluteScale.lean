module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules026To046WithPowersOfLinearInSinOrCos
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealPowers
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Restore the release selectors without a sign test on the scale. -/
def negativeSineScaleWrittenChart (r : CalculusRule) (id : String) : CalculusRule :=
  { r with id := id, conditions := [.gt (.var "b") (.int 0), .gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.int 0), .eq (.var "A") (.var "B")] }

def rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAsPrinted : CalculusRule :=
  negativeSineScaleWrittenChart rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting "integration.rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAsPrinted"

private noncomputable def scaleSample (s : String) : ℝ :=
  if s = "e" then -(Real.pi / 6) else if s = "d" then -1 else if s = "a" then 2 else if s = "b" then 3 else 1

private theorem sine_near_negative_half : ∀ᶠ v : ℝ in 𝓝 0, -(3/5 : ℝ) < Real.sin (-(Real.pi / 6) + v) ∧ Real.sin (-(Real.pi / 6) + v) < -(2/5 : ℝ) := by
  have H : Continuous (fun v : ℝ => Real.sin (-(Real.pi / 6) + v)) := by fun_prop
  exact H.continuousAt.eventually (Ioo_mem_nhds (by norm_num [Real.sin_neg, Real.sin_pi_div_six]) (by norm_num [Real.sin_neg, Real.sin_pi_div_six]))

/-- At `d=−1` and phase `−π/6` the source is regular but the written residual has a negative root argument. -/
theorem rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAsPrinted_not_holds_real : ¬ rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAsPrinted.HoldsForAllExponents .real := by
  refine CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real ?_
  intro h
  let r := rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl scaleSample (0 : ℝ)
    ?_ ?_ r.integrals[0] (by simp [r, rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAsPrinted, negativeSineScaleWrittenChart, rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting]) ?_ h
  · intro c hc
    simp only [r, rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAsPrinted, negativeSineScaleWrittenChart, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        PowerExtension.real, scaleSample, Real.rpow_natCast, intValue?_eq_some_iff]
  · filter_upwards [sine_near_negative_half] with v hv
    have hn : Real.sin (-(Real.pi / 6) + v) < 0 := by linarith [hv.2]
    have hp : 0 < 2 + 3 * Real.sin (-(Real.pi / 6) + v) := by linarith [hv.1]
    have hInv : 0 < -(Real.sin (-(Real.pi / 6) + v)) := neg_pos.mpr hn
    norm_num [r, rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAsPrinted, negativeSineScaleWrittenChart, rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,
      scaleSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
      Function.update, RealFunctions.csc, hv.1, hn.ne, hn.le, hn, hp.le, hp, Real.sqrt_ne_zero', intValue?_eq_some_iff, hInv, hInv.le, hInv.ne', RealPowerIsDefined]
  · norm_num [r, rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAsPrinted, negativeSineScaleWrittenChart, rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,
      scaleSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
      Function.update, Real.sin_neg, Real.sin_pi_div_six, Real.rpow_neg_one, intValue?_eq_some_iff]

abbrev sineRootScaleSine : Expr := .app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))

abbrev normalizedSineRootResidual : Expr :=
  .app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") sineRootScaleSine))
    (.pow (.app2 .mul (.app2 .root (.app1 .abs sineRootScaleSine) (.int 2))
      (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") sineRootScaleSine)) (.int 2))) (.int (-1)))

abbrev normalizedSineRootFactor : Expr :=
  .pow (.app2 .root (.app1 .abs (.var "d")) (.int 2)) (.int (-1))

/-- Keep the source unchanged and normalize the residual root by absolute value. -/
def rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAsPrinted with
    id := "integration.rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAbsoluteValueForm"
    result := .app2 .mul normalizedSineRootFactor (.var "I1")
    integrals := [("I1", normalizedSineRootResidual)] }

theorem rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAbsoluteValueForm_holds_real :
    rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAbsoluteValueForm.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_factor_values_near (by decide) fun env _ _ _ => ?_
  refine ⟨(√|env "d"|)⁻¹, .of_forall fun x hx => ?_⟩
  unfold rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAbsoluteValueForm rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAsPrinted negativeSineScaleWrittenChart rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting at hx ⊢
  simp only [Toolkit.productExpression, Toolkit.sumExpression, Toolkit.variableExpression, Toolkit.powerExpression, Toolkit.rootExpression, Toolkit.integerExpression] at hx
  dsimp only [AllIntegrandsDefined, sineRootScaleSine, normalizedSineRootResidual, normalizedSineRootFactor]
  slope_values [normalizedSineRootResidual] at hx ⊢
  simp only [FieldInterpretation.real, PowerExtension.real, RealFunctions.csc,
    intValue_real_two, Int.reduceNeg, true_and, and_true, forall_const] at hx ⊢

  generalize Real.sin (env "e" + env "f" * x) = u at hx ⊢
  have he : √(env "d" * u) = √|env "d"| * √|u| := by
    rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul, abs_of_nonneg hx.1.2]
  rw [he] at hx ⊢
  obtain ⟨hA, hd, hu⟩ := mul_ne_zero_iff.mp hx.2 |>.imp_right mul_ne_zero_iff.mp
  refine ⟨⟨⟨abs_nonneg _, hx.1.1⟩, mul_ne_zero hu hA⟩, ⟨abs_nonneg _, hd⟩, ?_⟩
  simp only [mul_inv_rev]
  ring

end OSR.Rubi
